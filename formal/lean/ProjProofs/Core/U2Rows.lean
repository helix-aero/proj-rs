import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: what it takes from the rows of the database, and the axes of a system -/

namespace ProjModel.U2Rows

open ProjModel Gen.bin.cs2cs Gen.outside

variable {α : Type} [Num α]

/-! ## The first of the best rows -/

/-- `r` is, among the rows that were read, the first whose rank no other row is below. -/
def u2_First {ε β : Type} (key : β → Int) (rows : Array (Except ε β)) (r : β) : Prop :=
  ∃ before after, rows.toList.filterMap Except.toOption = before ++ r :: after ∧
    (∀ x ∈ before, key r < key x) ∧ ∀ x ∈ after, key r ≤ key x

private def u2_step {ε β : Type} (key : β → Int) (s : Option β) : Except ε β → Option β
  | .error _ => s
  | .ok v => match s with
    | some c => if key c ≤ key v then some c else some v
    | none => some v

private theorem u2_steps {ε β : Type} (key : β → Int) (l : List (Except ε β)) : ∀ c r : β,
    l.foldl (u2_step key) (some c) = some r ↔
      (r = c ∧ ∀ x ∈ l.filterMap Except.toOption, key c ≤ key x) ∨
        (key r < key c ∧ ∃ before after, l.filterMap Except.toOption = before ++ r :: after ∧
          (∀ x ∈ before, key r < key x) ∧ ∀ x ∈ after, key r ≤ key x) := by
  induction l with
  | nil => intro c r; simp [eq_comm]
  | cons a l ih =>
    intro c r
    rw [List.foldl_cons]
    cases a with
    | error e => simpa [u2_step, Except.toOption, List.filterMap_cons] using ih c r
    | ok v =>
      have e : (Except.ok v :: l : List (Except ε β)).filterMap Except.toOption = v :: l.filterMap Except.toOption := rfl
      simp only [u2_step, e]
      by_cases h : key c ≤ key v
      · rw [ite_eq_left h, ih]
        constructor
        · rintro (⟨rfl, h1⟩ | ⟨h1, b, d, h2, h3, h4⟩)
          · exact Or.inl ⟨rfl, List.forall_mem_cons.mpr ⟨h, h1⟩⟩
          · exact Or.inr ⟨h1, v :: b, d, by rw [h2]; rfl, List.forall_mem_cons.mpr ⟨by omega, h3⟩, h4⟩
        · rintro (⟨rfl, h1⟩ | ⟨h1, b, d, h2, h3, h4⟩)
          · exact Or.inl ⟨rfl, (List.forall_mem_cons.mp h1).2⟩
          · cases b with
            | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj h2; omega
            | cons w b => obtain ⟨rfl, h5⟩ := List.cons.inj h2; exact Or.inr ⟨h1, b, d, h5, (List.forall_mem_cons.mp h3).2, h4⟩
      · rw [ite_eq_right h, ih]
        constructor
        · rintro (⟨rfl, h1⟩ | ⟨h1, b, d, h2, h3, h4⟩)
          · exact Or.inr ⟨by omega, [], _, rfl, by simp, h1⟩
          · exact Or.inr ⟨by omega, v :: b, d, by rw [h2]; rfl, List.forall_mem_cons.mpr ⟨h1, h3⟩, h4⟩
        · rintro (⟨rfl, h1⟩ | ⟨h1, b, d, h2, h3, h4⟩)
          · exact absurd (List.forall_mem_cons.mp h1).1 h
          · cases b with
            | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj h2; exact Or.inl ⟨rfl, h4⟩
            | cons w b => obtain ⟨rfl, h5⟩ := List.cons.inj h2; exact Or.inr ⟨(List.forall_mem_cons.mp h3).1, b, d, h5, (List.forall_mem_cons.mp h3).2, h4⟩

private theorem u2_first {ε β : Type} (key : β → Int) (rows : Array (Except ε β)) (r : β) :
    rows.toList.foldl (u2_step key) none = some r ↔ u2_First key rows r := by
  unfold u2_First
  generalize rows.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    cases a with
    | error e => simpa [u2_step, Except.toOption, List.filterMap_cons] using ih
    | ok v =>
      have e : (Except.ok v :: l : List (Except ε β)).filterMap Except.toOption = v :: l.filterMap Except.toOption := rfl
      simp only [u2_step, e]
      rw [u2_steps]
      constructor
      · rintro (⟨rfl, h1⟩ | ⟨h1, b, d, h2, h3, h4⟩)
        · exact ⟨[], _, rfl, by simp, h1⟩
        · exact ⟨v :: b, d, by rw [h2]; rfl, List.forall_mem_cons.mpr ⟨h1, h3⟩, h4⟩
      · rintro ⟨b, d, h2, h3, h4⟩
        cases b with
        | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj h2; exact Or.inl ⟨rfl, h4⟩
        | cons w b => obtain ⟨rfl, h5⟩ := List.cons.inj h2; exact Or.inr ⟨(List.forall_mem_cons.mp h3).1, b, d, h5, (List.forall_mem_cons.mp h3).2, h4⟩

private theorem u2_loop {m : Type → Type} [Monad m] [LawfulMonad m] {ε β : Type} (key : β → Int) (l : List (Except ε β))
    (f : Except ε β → Option β → m (ForInStep (Option β))) (hf : ∀ x s, f x s = pure (.yield (u2_step key s x))) :
    ∀ s, forIn l s f = pure (l.foldl (u2_step key) s) := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; rw [List.forIn_cons, hf, pure_bind]; exact ih _

/-- What `named_row` reads in a row: a code and a type. -/
def u2_code_kind (row : Row α) : Except SqlError (Int × String) := do
  let code ← cell_i64 (α := α) row 0
  let kind ← Row.get_text (α := α) row 1
  return (code, kind)

/-- What `named_any` reads in a row: an authority, a code and a type. -/
def u2_full_row (row : Row α) : Except SqlError (String × Int × String) := do
  let auth ← Row.get_text (α := α) row 0
  let code ← cell_i64 (α := α) row 1
  let kind ← Row.get_text (α := α) row 2
  return (auth, code, kind)

theorem u2_named_row (db : Connection α) (sql name : String) (r : Int × String) :
    named_row (α := α) db sql name = some r ↔ ∃ rows, db.ask sql #[.Text (Rs.bytes name)] = .ok rows ∧
      u2_First (fun x => rank (α := α) x.2) (rows.map (u2_code_kind (α := α))) r := by
  have e : named_row (α := α) db sql name = match db.ask sql #[.Text (Rs.bytes name)] with
      | .error _ => none
      | .ok rows => (rows.map (u2_code_kind (α := α))).toList.foldl (u2_step fun x => rank (α := α) x.2) none := by
    unfold named_row Connection.prepare Statement.query_map
    simp only [Except.toOption, u2_code_kind, bind, Option.bind, Except.bind, pure, Except.pure]
    cases db.ask sql #[.Text (Rs.bytes name)] with
    | error e => rfl
    | ok rows =>
      simp only
      rw [← Array.forIn_toList]
      erw [u2_loop (m := Option) (fun x : Int × String => rank (α := α) x.2)]
      · rfl
      · intro x s
        cases x with
        | error e => rfl
        | ok v => cases s <;> simp only [u2_step] <;> (try split_ifs) <;> rfl
  rw [e]
  cases db.ask sql #[.Text (Rs.bytes name)] with
  | error e => simp
  | ok rows => simp only [Except.ok.injEq, exists_eq_left', u2_first]

private theorem u2_fold_named (rows : Array (Except SqlError (String × Int × String))) :
    fold_named (α := α) rows = rows.toList.foldl (u2_step fun x => rank (α := α) x.2.2) none := by
  unfold fold_named
  simp only [Id.run]
  rw [← Array.forIn_toList]
  erw [u2_loop (m := Id) (fun x : String × Int × String => rank (α := α) x.2.2)]
  · rfl
  · intro x s
    cases x with
    | error e => rfl
    | ok v => cases s <;> simp only [u2_step] <;> (try split_ifs) <;> rfl

private theorem u2_nothing {ε β : Type} (key : β → Int) (rows : Array (Except ε β)) :
    rows.toList.foldl (u2_step key) none = none ↔ ∀ x ∈ rows, ∃ e, x = .error e := by
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · intro h x hx
    cases x with
    | error e => exact ⟨e, rfl⟩
    | ok v =>
      exfalso
      have hv : v ∈ rows.toList.filterMap Except.toOption := List.mem_filterMap.mpr ⟨.ok v, by simpa using hx, rfl⟩
      cases hr : rows.toList.foldl (u2_step key) none with
      | some r => exact h r hr
      | none =>
        have : ∀ (l : List (Except ε β)) (s : Option β), l.foldl (u2_step key) s = none → l.filterMap Except.toOption = [] := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons a l ih =>
            intro s hs
            rw [List.foldl_cons] at hs
            cases a with
            | error e => exact ih _ hs
            | ok v =>
              exfalso
              have some_stays : ∀ (l : List (Except ε β)) (c : β), l.foldl (u2_step key) (some c) ≠ none := by
                intro l
                induction l with
                | nil => intro c; simp
                | cons a l ih =>
                  intro c
                  rw [List.foldl_cons]
                  cases a with
                  | error e => exact ih c
                  | ok v => simp only [u2_step]; split_ifs <;> exact ih _
              cases s with
              | none => exact some_stays l v hs
              | some c => simp only [u2_step] at hs; split_ifs at hs <;> exact some_stays l _ hs
        rw [this _ _ hr] at hv
        cases hv
  · intro h r hr
    obtain ⟨b, d, e, _⟩ := (u2_first key rows r).mp hr
    have : r ∈ rows.toList.filterMap Except.toOption := by rw [e]; simp
    obtain ⟨x, hx, hv⟩ := List.mem_filterMap.mp this
    obtain ⟨e, rfl⟩ := h x (by simpa using hx)
    cases hv

/-- The statement that looks a name up, and the one that looks an alias up. -/
def u2_by_name : String := "SELECT auth_name, code, type FROM crs_view\n             WHERE name = ?1 AND deprecated = 0 ORDER BY code"
def u2_by_alias : String := "SELECT c.auth_name, c.code, c.type\n             FROM alias_name a\n             JOIN crs_view c ON c.auth_name = a.auth_name AND c.code = a.code\n             WHERE a.alt_name = ?1 AND c.deprecated = 0\n             ORDER BY c.code"

/-- The rows a statement gives for a name; `none` when it is refused. -/
def u2_rows (db : Connection α) (sql name : String) : Option (Array (Except SqlError (String × Int × String))) :=
  (db.ask sql #[.Text (Rs.bytes name)]).toOption.map fun rows => rows.map (u2_full_row (α := α))

theorem u2_named_any (db : Connection α) (name : String) (r : String × Int × String) :
    named_any (α := α) db name = some r ↔ ∃ direct, u2_rows db u2_by_name name = some direct ∧
      (u2_First (fun x => rank (α := α) x.2.2) direct r ∨ (∀ x ∈ direct, ∃ e, x = .error e) ∧
        ∃ aliased, u2_rows db u2_by_alias name = some aliased ∧ u2_First (fun x => rank (α := α) x.2.2) aliased r) := by
  have e : named_any (α := α) db name = (u2_rows db u2_by_name name).bind fun direct =>
      match fold_named (α := α) direct with
      | some found => some found
      | none => (u2_rows db u2_by_alias name).bind fun aliased => fold_named (α := α) aliased := by
    unfold named_any u2_rows Connection.prepare Statement.query_map
    simp only [Except.toOption, u2_full_row, bind, Option.bind, Except.bind, pure, Except.pure]
    cases h1 : db.ask u2_by_name #[.Text (Rs.bytes name)] with
    | error e => unfold u2_by_name at h1; simp only [h1]; rfl
    | ok rows =>
      unfold u2_by_name at h1
      simp only [h1, Option.map_some]
      split
      · rename_i h; 
        have h' : fold_named (α := α) (rows.map (u2_full_row (α := α))) = some _ := h
        simp only [h']
      · rename_i h
        cases hf : fold_named (α := α) (rows.map _) with
        | some f => exact absurd hf (h f)
        | none =>
          cases h2 : db.ask u2_by_alias #[.Text (Rs.bytes name)] with
          | error e => unfold u2_by_alias at h2; simp only [h2]; rfl
          | ok rows => unfold u2_by_alias at h2; simp only [h2]; rfl
  rw [e]
  cases u2_rows db u2_by_name name with
  | none => simp
  | some direct =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
    cases h : fold_named (α := α) direct with
    | some f =>
      rw [u2_fold_named] at h
      have hn : ¬ ∀ x ∈ direct, ∃ e, x = .error e := by rw [← u2_nothing (fun x => rank (α := α) x.2.2), h]; simp
      simp only [hn, false_and, or_false]
      rw [← u2_first, h]
    | none =>
      rw [u2_fold_named] at h
      have hn := (u2_nothing _ _).mp h
      have hf : ¬ u2_First (fun x => rank (α := α) x.2.2) direct r := by rw [← u2_first, h]; simp
      simp only [hf, false_or, Option.bind_eq_some_iff]
      refine ⟨fun ⟨a, h1, h2⟩ => ⟨hn, a, h1, ?_⟩, fun ⟨_, a, h1, h2⟩ => ⟨a, h1, ?_⟩⟩
      · rwa [u2_fold_named, u2_first] at h2
      · rwa [u2_fold_named, u2_first]

/-! ## The first row of a query -/

theorem u2_query_type (db : Connection α) (auth code : String) :
    query_type (α := α) db auth code =
      match db.ask "SELECT type FROM crs_view WHERE auth_name = ?1 AND code = ?2" #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] with
      | .error e => .error e
      | .ok rows => match rows[0]? with
        | some row => Row.get_text (α := α) row 0
        | none => .error .QueryReturnedNoRows := by
  unfold query_type Connection.query_row
  simp only [bind, Except.bind]
  cases db.ask "SELECT type FROM crs_view WHERE auth_name = ?1 AND code = ?2" #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] with
  | error e => rfl
  | ok rows =>
    have e : Rs.getO rows 0 = rows[0]? := rfl
    simp only [e]
    cases rows[0]? <;> rfl

theorem u2_projected_base (db : Connection α) (auth code : String) (r : String × String) :
    projected_base (α := α) db auth code = some r ↔ ∃ rows row,
      db.ask "SELECT geodetic_crs_auth_name, geodetic_crs_code\n         FROM projected_crs WHERE auth_name = ?1 AND code = ?2"
        #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] = .ok rows ∧ rows[0]? = some row ∧
      Row.get_text (α := α) row 0 = .ok r.1 ∧ cell_code (α := α) row 1 = .ok r.2 := by
  unfold projected_base Connection.query_row
  simp only [bind, Except.bind]
  cases h : db.ask "SELECT geodetic_crs_auth_name, geodetic_crs_code\n         FROM projected_crs WHERE auth_name = ?1 AND code = ?2"
      #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] with
  | error e => simp [Except.toOption]
  | ok rows =>
    have e : Rs.getO rows 0 = rows[0]? := rfl
    simp only [e, Except.ok.injEq, exists_and_left, exists_eq_left']
    cases hr : rows[0]? with
    | none => simp [hr, Except.toOption, throw, throwThe, MonadExceptOf.throw]
    | some row =>
      obtain ⟨a, c⟩ := r
      simp only [hr, Option.some.injEq, exists_eq_left']
      cases Row.get_text (α := α) row 0 with
      | error e => simp [Except.toOption]
      | ok x => cases cell_code (α := α) row 1 <;> simp [Except.toOption, pure, Except.pure]

theorem u2_projected_datum_dynamic (db : Connection α) (auth code : String) :
    projected_datum_dynamic (α := α) db auth code = match projected_base (α := α) db auth code with
      | some (base_auth, base_code) => datum_is_dynamic (α := α) db base_auth base_code
      | none => false := by
  unfold projected_datum_dynamic projected_base
  simp only [Id.run]
  generalize Connection.query_row (α := α) (T' := String × String) db _ _ _ = q
  cases q <;> rfl

/-! ## A definition written as WKT or PROJJSON -/

private theorem u2_ends (s : String) (cs : Array Char) :
    Rs.endsWith s (Rs.pAny cs) = true ↔ ∃ c ∈ cs, s.toList.getLast? = some c := by
  unfold Rs.endsWith
  rw [List.any_eq_true, ← String.length_toList]
  generalize s.toList = l
  constructor
  · rintro ⟨k, hk, h⟩
    rw [beq_iff_eq] at h
    cases hd : l.drop k with
    | nil => rw [hd] at h; simp [Rs.pAny, Rs.pFn] at h
    | cons c t =>
      rw [hd] at h
      simp only [Rs.pAny, Rs.pFn] at h
      split_ifs at h with hc
      · have hl : (l.drop k).length = 1 := by rw [List.length_drop]; simp only [Option.some.injEq] at h; omega
        have ht : t = [] := by rw [hd] at hl; simpa using hl
        refine ⟨c, by simpa using hc, ?_⟩
        rw [← List.take_append_drop k l, hd, ht]; simp
  · rintro ⟨c, hc, h⟩
    obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp h
    refine ⟨t.length, by simp, ?_⟩
    simp [Rs.pAny, Rs.pFn, hc]

theorem u2_object_text (definition : String) :
    object_text (α := α) definition =
      if (∃ c ∈ [']', '}', ')'], (Rs.trim definition).toList.getLast? = some c) ∧ explicit_proj (α := α) definition = none then
        match Gen.iso19111.factory.DatabaseContext.create (α := α) with
        | .error _ => none
        | .ok db => (Gen.iso19111.json.create_from_user_input (α := α) (Rs.trim definition) db).toOption
      else none := by
  have h : (¬ Rs.endsWith (Rs.trim definition) (Rs.pAny #[']', '}', ')']) = true ∨ (explicit_proj (α := α) definition).isSome = true) ↔
      ¬ ((∃ c ∈ [']', '}', ')'], (Rs.trim definition).toList.getLast? = some c) ∧ explicit_proj (α := α) definition = none) := by
    rw [u2_ends, Option.isSome_iff_ne_none, not_and_or]
    simp
  unfold object_text
  simp only [h, ite_not]
  by_cases h1 : (∃ c ∈ [']', '}', ')'], (Rs.trim definition).toList.getLast? = some c) ∧ explicit_proj (α := α) definition = none
  · rw [ite_eq_left h1, ite_eq_left h1]
    cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
    | error e => rfl
    | ok db => simp only [Except.toOption, bind, Option.bind]
  · rw [ite_eq_right h1, ite_eq_right h1]

/-! ## The side of a system -/

/-- `base` is `crs` under `n` bound systems, one around the other. -/
inductive u2_Under : ℕ → Gen.iso19111.model.Crs α → Gen.iso19111.model.Crs α → Prop
  | base (crs) (h : ∀ b, crs ≠ .Bound b) : u2_Under 0 crs crs
  | bound (b : Gen.iso19111.model.BoundCRS α) (n crs) (h : u2_Under n b.source crs) : u2_Under (n + 1) (.Bound b) crs

/-- What the first axis of a system says of its side: nothing when it is neither a latitude nor a longitude. -/
def u2_axis_side (axes : Array (Gen.iso19111.model.Axis α)) : Side α :=
  match axes[0]? with
  | none => { layout := .Other, dynamic := false, lat_first := false }
  | some axis =>
    let name := Rs.lower axis.name
    let to_degrees := Rs.toDegrees (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) axis.unit)
    if Rs.contains name (Rs.pStr "latitude") = true ∨ Rs.contains name (Rs.pStr "longitude") = true then
      { layout := if Num.abs (to_degrees - 1.0) < 1.0e-9 then .DegreeLongLat else .AngularLongLat to_degrees
        dynamic := false
        lat_first := Rs.contains name (Rs.pStr "latitude") }
    else { layout := .Other, dynamic := false, lat_first := false }

private theorem u2_side_once (f : Gen.iso19111.model.Crs α → Side α) (crs : Gen.iso19111.model.Crs α) :
    side_of.once (α := α) f crs = match crs with
      | .Bound b => f b.source
      | .Projected _ => { layout := .Projected, dynamic := false, lat_first := false }
      | .Geographic g => u2_axis_side (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) g))
      | .Geodetic g => u2_axis_side (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) g))
      | _ => { layout := .Other, dynamic := false, lat_first := false } := by
  have key : ∀ axes : Array (Gen.iso19111.model.Axis α), (Id.run do
      let some axis := Rs.getO axes 0
        | return Side.other (α := α)
      let name := Rs.lower (Gen.iso19111.model.Axis.name' (α := α) axis)
      let lat_first := Rs.contains name (Rs.pStr "latitude")
      if (¬ (lat_first = true)) ∧ (¬ ((Rs.contains name (Rs.pStr "longitude")) = true)) then
        return Side.other (α := α)
      let to_degrees := Rs.toDegrees (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis))
      return ({ layout := if (Num.abs (to_degrees - (1.0 : α))) < (1.0e-9 : α) then .DegreeLongLat else (.AngularLongLat to_degrees), dynamic := false, lat_first := lat_first } : (Side α)))
      = u2_axis_side axes := by
    intro axes
    unfold u2_axis_side
    have e : Rs.getO axes 0 = axes[0]? := rfl
    rw [e]
    cases axes[0]? with
    | none => rfl
    | some axis =>
      have n1 : Gen.iso19111.model.Axis.name' (α := α) axis = axis.name := rfl
      have n2 : Gen.iso19111.model.Axis.unit' (α := α) axis = axis.unit := rfl
      simp only [n1, n2, ← not_or, ite_not]
      split_ifs <;> rfl
  cases crs <;> first | rfl | exact key _

theorem u2_side_of (n : ℕ) (crs base : Gen.iso19111.model.Crs α) (h : u2_Under n crs base) (hn : n ≤ Rs.loopFuel) :
    side_of (α := α) crs = match (generalizing := false) base with
      | .Projected _ => { layout := .Projected, dynamic := false, lat_first := false }
      | .Geographic g => u2_axis_side (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) g))
      | .Geodetic g => u2_axis_side (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) g))
      | _ => { layout := .Other, dynamic := false, lat_first := false } := by
  unfold side_of
  generalize Rs.loopFuel = k at hn
  induction h generalizing k with
  | base crs h =>
    rw [u2_side_once]
    cases crs with
    | Bound b => exact absurd rfl (h b)
    | _ => rfl
  | bound b n crs h ih =>
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [u2_side_once]
    exact ih k (by omega)

end ProjModel.U2Rows
