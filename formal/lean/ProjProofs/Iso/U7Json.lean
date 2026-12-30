import ProjProofs.Reals
import ProjModel.Gen.iso19111.json_read.s04
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s04

/-! # The strict PROJJSON reader: properties, engineering, parametric and temporal CRSs -/

namespace ProjModel.U7Json

open ProjModel Gen.iso19111.json_read Gen.iso19111.model Gen.iso19111.niche

local notation "Obj" => Gen.crs_text.Object
local notation "Val" => Gen.crs_text.Value

variable {α : Type} [Num α]

theorem u7_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} :
    (x >>= f) = .ok c ↔ ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | ok b => exact ⟨fun h => ⟨b, rfl, h⟩, fun ⟨_, h, k⟩ => by cases h; exact k⟩

theorem u7_loop {β σ ρ τ ε : Type} (g : β → Except ε τ) (add : σ → τ → σ) (l : Array β)
    (f : β → Option ρ × σ → Except ε (ForInStep (Option ρ × σ)))
    (hf : ∀ x s, f x s = (g x).map fun y => ForInStep.yield (none, add s.2 y)) (a : σ) :
    (forIn l (none, a) f : Except ε _) = (l.toList.mapM g).map fun y => (none, y.foldl add a) := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    rw [List.forIn_cons, hf, List.mapM_cons]
    cases g c with
    | error e => rfl
    | ok y =>
      show (forIn l (none, add a y) f : Except ε _) = _
      rw [ih]
      cases l.mapM g <;> rfl

theorem u7_add_ids (l : List Identifier) (i : Identified α) :
    l.foldl (fun i y => { i with identifiers := i.identifiers.push y }) i = { i with identifiers := i.identifiers ++ l.toArray } := by
  induction l generalizing i with
  | nil => cases i; simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp

theorem u7_add_domains (l : List (ObjectDomain α)) (i : Identified α) :
    l.foldl (fun i y => { i with domains := i.domains.push y }) i = { i with domains := i.domains ++ l.toArray } := by
  induction l generalizing i with
  | nil => cases i; simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp

/-- One member of `ids`. -/
def u7_id (r : Reader α) (o : Obj α) (v : Val α) : Except FactoryError Identifier :=
  match v with
  | .Object x => r.build_id o x
  | _ => invalid (α := α) "Unexpected type for value of \"ids\" child"

/-- The identifiers of an object: all those of `ids`, else the one of `id`, else none. -/
def u7_ids (r : Reader α) (o : Obj α) : Except FactoryError (List Identifier) :=
  if contains o "ids" = true then get_array o "ids" >>= fun l => l.toList.mapM (u7_id r o)
  else if contains o "id" = true then get_object o "id" >>= fun x => (r.build_id o x).map fun i => [i]
  else .ok []

/-- One member of `usages`: an object that has a usage in it. -/
def u7_usage (v : Val α) : Except FactoryError (ObjectDomain α) :=
  match v with
  | .Object x => Reader.build_domain x >>= fun d => match d with
    | some d => .ok d
    | none => invalid (α := α) "missing children in \"usages\" child"
  | _ => invalid (α := α) "Unexpected type for value of \"usages\" child"

/-- The usages of an object: all those of `usages`, else the one written in the object itself, if any. -/
def u7_usages (o : Obj α) : Except FactoryError (List (ObjectDomain α)) :=
  if contains o "usages" = true then get_value o "usages" >>= fun v => match v with
    | .Array l => l.toList.mapM u7_usage
    | _ => invalid (α := α) "Unexpected type for value of \"usages\""
  else (Reader.build_domain o).map Option.toList

local macro "u7_tail" o:ident : tactic => `(tactic| (
  by_cases h2 : contains $o "remarks" = true <;> simp only [h2, ↓reduceIte]
  on_goal 1 => cases get_string $o "remarks" with
    | error e => rfl
    | ok t => ?_
  all_goals
    by_cases h3 : contains $o "usages" = true <;> simp only [h3, ↓reduceIte]
    · cases get_value $o "usages" with
      | error e => rfl
      | ok v =>
        cases v with
        | Array l =>
          simp only
          rw [u7_loop u7_usage (fun (i : Identified α) y => { i with domains := i.domains.push y }) l _ (by
            intro x s
            cases x with
            | Object x =>
              simp only [u7_usage]
              rcases Reader.build_domain x with - | - | d <;> rfl
            | _ => rfl)]
          cases l.toList.mapM u7_usage with
          | error e => rfl
          | ok l =>
            simp only [Except.map, u7_add_domains]
            cases Reader.build_vertical_extent $o <;> simp [Identified.named, pure, Except.pure]
        | _ => rfl
    · rcases Reader.build_domain $o with - | - | d
      · rfl
      all_goals cases Reader.build_vertical_extent $o <;> simp [Identified.named, pure, Except.pure, Except.map]))

/-- For every object and name: what the reader keeps of an object besides its own members, or the first refusal, in this order:
the identifiers, the remarks, the usages, the vertical extent. Nothing else is filled in. -/
theorem u7_properties_named (r : Reader α) (o : Obj α) (n : String) : r.properties_named o n = (do
    let ids ← u7_ids r o
    let remarks ← if contains o "remarks" = true then get_string o "remarks" else .ok ""
    let usages ← u7_usages o
    let extent ← Reader.build_vertical_extent o
    .ok { Identified.named (α := α) n with
      identifiers := ids.toArray, remarks := remarks, domains := usages.toArray, vertical_extent := extent }) := by
  unfold Reader.properties_named
  simp only [u7_ids, u7_usages]
  by_cases h1 : contains o "ids" = true <;> simp only [h1, ↓reduceIte]
  · cases get_array o "ids" with
    | error e => rfl
    | ok l =>
      simp only [bind, Except.bind]
      rw [u7_loop (u7_id r o) (fun (i : Identified α) y => { i with identifiers := i.identifiers.push y }) l _ (by
        intro x s
        cases x with
        | Object x => simp only [u7_id]; cases r.build_id o x <;> rfl
        | _ => rfl)]
      cases l.toList.mapM (u7_id r o) with
      | error e => rfl
      | ok l =>
        simp only [Except.map, u7_add_ids]
        u7_tail o
  · by_cases h : contains o "id" = true <;> simp only [h, ↓reduceIte, bind, Except.bind]
    · cases get_object o "id" with
      | error e => rfl
      | ok x =>
        simp only
        cases r.build_id o x with
        | error e => rfl
        | ok i =>
          simp only [Except.map]
          u7_tail o
    · u7_tail o

/-! ### Datums and CRSs with a datum and a coordinate system of one kind -/

/-- A datum of this kind has the properties of its object and the anchor written in it. -/
theorem u7_datum_identified (r : Reader α) (o : Obj α) (i : Identified α) :
    (r.build_datum_identified o = .ok i ↔ ∃ p a, r.properties o = .ok p ∧ Reader.anchor o = .ok a ∧ i = { p with anchor := a }) ∧
    r.build_engineering_datum o = (r.build_datum_identified o).map (fun p => { identified := p }) ∧
    r.build_parametric_datum o = (r.build_datum_identified o).map (fun p => { identified := p }) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Reader.build_datum_identified
    simp only [u7_bind_ok]
    constructor
    · rintro ⟨p, hp, a, ha, h⟩; cases h; exact ⟨p, a, hp, ha, rfl⟩
    · rintro ⟨p, a, hp, ha, rfl⟩; exact ⟨p, hp, a, ha, rfl⟩
  · unfold Reader.build_engineering_datum; cases r.build_datum_identified o <;> rfl
  · unfold Reader.build_parametric_datum; cases r.build_datum_identified o <;> rfl

/-- An engineering CRS is given exactly when its datum, its coordinate system, of any kind, and its properties are read. -/
theorem u7_engineering_crs (r : Reader α) (o : Obj α) (c : EngineeringCRS α) : r.build_engineering_crs o = .ok c ↔
    ∃ d s, get_object o "datum" = .ok d ∧ r.build_engineering_datum d = .ok c.datum ∧ get_object o "coordinate_system" = .ok s ∧
      r.build_cs s = .ok c.coordinate_system ∧ r.properties o = .ok c.identified := by
  unfold Reader.build_engineering_crs
  simp only [u7_bind_ok]
  constructor
  · rintro ⟨d, hd, x, hx, s, hs, y, hy, p, hp, h⟩
    cases h
    exact ⟨d, s, hd, hx, hs, hy, hp⟩
  · rintro ⟨d, s, hd, hx, hs, hy, hp⟩
    exact ⟨d, hd, _, hx, s, hs, _, hy, _, hp, by cases c; rfl⟩

/-- A parametric CRS is given exactly when its datum and its properties are read and its coordinate system is a parametric one. -/
theorem u7_parametric_crs (r : Reader α) (o : Obj α) (c : ParametricCRS α) : r.build_parametric_crs o = .ok c ↔
    ∃ d s, get_object o "datum" = .ok d ∧ r.build_parametric_datum d = .ok c.datum ∧ get_object o "coordinate_system" = .ok s ∧
      r.build_cs s = .ok (.Parametric c.coordinate_system) ∧ r.properties o = .ok c.identified := by
  unfold Reader.build_parametric_crs
  simp only [u7_bind_ok]
  constructor
  · rintro ⟨d, hd, x, hx, s, hs, y, hy, h⟩
    split at h
    · obtain ⟨p, hp, h⟩ := u7_bind_ok.1 h
      cases h
      exact ⟨d, s, hd, hx, hs, hy, hp⟩
    · cases h
  · rintro ⟨d, s, hd, hx, hs, hy, hp⟩
    exact ⟨d, hd, _, hx, s, hs, _, hy, u7_bind_ok.2 ⟨_, hp, by cases c; rfl⟩⟩

/-- A temporal datum is given exactly when it has a calendar and its properties are read; its origin is the one written, or empty. -/
theorem u7_temporal_datum (r : Reader α) (o : Obj α) (d : TemporalDatum α) : r.build_temporal_datum o = .ok d ↔
    get_string o "calendar" = .ok d.calendar ∧
      (if contains o "time_origin" = true then get_string o "time_origin" = .ok d.origin else d.origin = "") ∧
      r.properties o = .ok d.identified := by
  unfold Reader.build_temporal_datum
  simp only [u7_bind_ok]
  constructor
  · rintro ⟨c, hc, h⟩
    split at h
    · next k =>
      obtain ⟨t, ht, h⟩ := u7_bind_ok.1 h
      obtain ⟨p, hp, h⟩ := u7_bind_ok.1 h
      cases h
      exact ⟨hc, by rw [ite_eq_left k]; exact ht, hp⟩
    · next k =>
      obtain ⟨p, hp, h⟩ := u7_bind_ok.1 h
      cases h
      exact ⟨hc, by rw [ite_eq_right k], hp⟩
  · rintro ⟨hc, ht, hp⟩
    refine ⟨_, hc, ?_⟩
    split
    · next k =>
      rw [ite_eq_left k] at ht
      exact u7_bind_ok.2 ⟨_, ht, u7_bind_ok.2 ⟨_, hp, by cases d; rfl⟩⟩
    · next k =>
      rw [ite_eq_right k] at ht
      refine u7_bind_ok.2 ⟨_, hp, ?_⟩
      obtain ⟨i, c, t⟩ := d
      cases ht
      rfl

/-- A temporal CRS is given exactly when its datum and its properties are read and its coordinate system is a temporal one. -/
theorem u7_temporal_crs (r : Reader α) (o : Obj α) (c : TemporalCRS α) : r.build_temporal_crs o = .ok c ↔
    ∃ d s, get_object o "datum" = .ok d ∧ r.build_temporal_datum d = .ok c.datum ∧ get_object o "coordinate_system" = .ok s ∧
      r.build_cs s = .ok (.Temporal c.coordinate_system) ∧ r.properties o = .ok c.identified := by
  unfold Reader.build_temporal_crs
  simp only [u7_bind_ok]
  constructor
  · rintro ⟨d, hd, x, hx, s, hs, y, hy, h⟩
    split at h
    · obtain ⟨p, hp, h⟩ := u7_bind_ok.1 h
      cases h
      exact ⟨d, s, hd, hx, hs, hy, hp⟩
    · cases h
  · rintro ⟨d, s, hd, hx, hs, hy, hp⟩
    exact ⟨d, hd, _, hx, s, hs, _, hy, u7_bind_ok.2 ⟨_, hp, by cases c; rfl⟩⟩

/-- By definition: a temporal system has this axis and this kind, and the properties of an object without a name; it is no other kind of system. -/
theorem u7_temporal_cs (a : Axis α) (k : TemporalCsKind) :
    temporal_cs a k = .Temporal { identified := Identified.named (α := α) "", axis := a, kind := k } := rfl

/-! ### Objects for the user, and whole numbers -/

/-- What was read is an object for the user, of the same kind and with the same content; an axis alone is not, and is given back. -/
theorem u7_user_object (j : JsonObject α) :
    (∀ a, Gen.iso19111.json.user_object j = .error a ↔ j = .Axis a) ∧
    ∀ u, Gen.iso19111.json.user_object j = .ok u ↔ (match u with
      | .Ellipsoid x => j = .Ellipsoid x
      | .PrimeMeridian x => j = .PrimeMeridian x
      | .GeodeticDatum x => j = .GeodeticReferenceFrame x
      | .VerticalDatum x => j = .VerticalReferenceFrame x
      | .EngineeringDatum x => j = .EngineeringDatum x
      | .ParametricDatum x => j = .ParametricDatum x
      | .TemporalDatum x => j = .TemporalDatum x
      | .Ensemble x => j = .DatumEnsemble x
      | .Operation (.Conversion x) => j = .Conversion x
      | .Operation (.Transformation x) => j = .Transformation x
      | .Operation (.Concatenated x) => j = .Concatenated x
      | .Crs x => j = .Crs x
      | .CoordinateMetadata x => j = .CoordinateMetadata x) := by
  constructor
  · intro a
    cases j <;> simp [Gen.iso19111.json.user_object, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · intro u
    cases j <;> cases u <;>
      simp [Gen.iso19111.json.user_object, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    all_goals (rename_i x; cases x <;> simp)

/-- A number is read as a whole number exactly when it is one, and then through its decimal digits, by the reader that is given;
with the reader of 32-bit integers it is the function that the rest of the model uses. -/
theorem u7_finite_integer {T : Type} [Inhabited T] (parse : String → Option T) (v : α) (x : ℝ) :
    Gen.iso19111.json.finite_integer_written parse v =
      (if Num.isFinite v = true ∧ Num.eq (v - Num.trunc v) (0.0 : α) then parse (Num.fixed 0 v) else none) ∧
    Gen.iso19111.json.finite_integer_written (fun s => (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) s).toOption) v =
      Gen.iso19111.json.finite_integer v ∧
    ((¬ ∃ n : ℤ, x = n) → Gen.iso19111.json.finite_integer_written parse x = none) ∧
    ∀ n : ℤ, Gen.iso19111.json.finite_integer_written parse (n : ℝ) = parse (Num.fixed 0 (n : ℝ)) := by
  have key : ∀ {β : Type} [Num β] (v : β), Gen.iso19111.json.finite_integer_written parse v =
      (if Num.isFinite v = true ∧ Num.eq (v - Num.trunc v) (0.0 : β) then parse (Num.fixed 0 v) else none) := by
    intro β _ v
    unfold Gen.iso19111.json.finite_integer_written
    by_cases a : Num.isFinite v = true <;> by_cases b : Num.eq (v - Num.trunc v) (0.0 : β) <;> simp [a, b, Id.run, pure]
  refine ⟨key v, rfl, ?_, ?_⟩
  · intro h
    rw [key]
    refine ite_eq_right fun ⟨_, k⟩ => h ?_
    have k : x = Num.trunc x := by
      have : x - Num.trunc x = (0.0 : ℝ) := by simpa using k
      norm_num at this; linarith
    change x = Real'.trunc x at k
    unfold Real'.trunc at k
    split at k <;> exact ⟨_, k⟩
  · intro n
    rw [key]
    refine ite_eq_left ⟨rfl, ?_⟩
    have : (Num.trunc (n : ℝ) : ℝ) = n := by
      change Real'.trunc (n : ℝ) = n
      unfold Real'.trunc
      split <;> simp
    rw [this]
    norm_num

end ProjModel.U7Json
