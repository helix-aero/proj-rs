import ProjProofs.Iso.M2Writer
import ProjModel.Gen.projinfo

/-! # `projinfo`: where each object and each line of the answers comes from -/

namespace ProjModel.N5Projinfo

open ProjModel Gen.iso19111 Gen.projinfo Gen.iso19111.insert.M2

variable {α : Type} [Num α]

local notation "Db" => Gen.iso19111.factory.DatabaseContext α
local notation "Obj" => Gen.iso19111.factory.AuthorityObject α

theorem ens_map_error {ε δ β : Type} {x : Except ε β} {f : ε → δ} {P : β → Prop} (h : Ens x P) :
    Ens (Except.mapError f x) P := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => cases e; exact h _ rfl

theorem ens_self {ε β : Type} (x : Except ε β) : Ens x (fun r => x = .ok r) := fun _ e => e

theorem find_mem {β : Type} {l : Array β} {p : β → Bool} {o : β} (h : l.find? p = some o) : o ∈ l :=
  Array.mem_of_find?_eq_some h

/-- Among the objects found, the one chosen is one of them, and no object is chosen exactly when none was found: with
objects found, the answer is one of them or an error. -/
theorem n5_settle (found : Array Obj) (text : String) (ties : Ties) :
    Ens (settle found text ties) fun r => (∀ o, r = some o → o ∈ found) ∧ (r = none ↔ found.size = 0) := by
  have some_of : ∀ o, o ∈ found → (∀ q, some o = some q → q ∈ found) ∧ (some o = none ↔ found.size = 0) := by
    intro o ho
    refine ⟨by rintro q ⟨⟩; exact ho, by simp, fun h => ?_⟩
    obtain ⟨i, hi, -⟩ := Array.mem_iff_getElem.1 ho
    omega
  unfold settle
  split
  · next h =>
    refine Ens.pure ?_
    by_cases z : found.size = 0
    · refine ⟨?_, ?_⟩
      · intro o ho; simp [Rs.getO, z] at ho
      · simp [Rs.getO, z]
    · have h1 : 0 < found.size := by omega
      have : Rs.getO found 0 = some found[0] := by simp [Rs.getO, h1]
      rw [this]
      exact some_of _ (Array.getElem_mem h1)
  · dsimp only
    split
    · refine Ens.bind (P := fun r : Option (Option Obj) × Unit => ∀ x, r.1 = some x → ∃ o ∈ found, x = some o) ?_ ?_
      · refine Ens.array _ _ (fun r : Option (Option Obj) × Unit => ∀ x, r.1 = some x → ∃ o ∈ found, x = some o) _ (by simp) ?_
        intro i s hs
        split
        · next o ho =>
          refine Ens.pure ?_
          rintro q ⟨⟩
          exact ⟨o, find_mem ho, rfl⟩
        · exact Ens.pure (by simp [ForInStep.value])
      · intro r hr
        split
        · next x hx =>
          obtain ⟨o, ho, rfl⟩ := hr x hx
          exact Ens.pure (some_of o ho)
        · split
          · exact Ens.pure (some_of _ (find_mem (by assumption)))
          · refine Ens.any ?_
            intro _
            exact Ens.throw
    · split
      · exact Ens.pure (some_of _ (find_mem (by assumption)))
      · refine Ens.any ?_
        intro _
        exact Ens.throw

/-- The list of the CRSs of an authority; without an authority, those of each authority of the database, all of them and no
other. -/
theorem n5_crs_infos (db : Db) (authority : String) (h : authority.isEmpty = true) :
    Ens (crs_infos db authority) fun r => ∀ i ∈ r, ∃ names, db.authorities = .ok names ∧ ∃ a ∈ names, ∃ l,
      (factory.AuthorityFactory.create db a).get_crs_info_list = .ok l ∧ i ∈ l := by
  unfold crs_infos
  simp only [h, not_true_eq_false, ite_false]
  refine Ens.bind (ens_map_error (ens_self _)) ?_
  intro names hn
  have key : ∀ l : List String, (∀ a ∈ l, a ∈ names) → ∀ s : Array (factory.CrsInfo α),
      (∀ i ∈ s, ∃ a ∈ names, ∃ l, (factory.AuthorityFactory.create db a).get_crs_info_list = .ok l ∧ i ∈ l) →
      Ens (forIn l s fun name all => do
        let t ← Except.mapError (fun (error : model.FactoryError) => (model.FactoryError.fmt (α := α) error "").toOption.getD "")
          (factory.AuthorityFactory.get_crs_info_list (factory.AuthorityFactory.create db name))
        pure (ForInStep.yield (all ++ t))) fun r => ∀ i ∈ r, ∃ a ∈ names, ∃ l,
          (factory.AuthorityFactory.create db a).get_crs_info_list = .ok l ∧ i ∈ l := by
    intro l
    induction l with
    | nil => intro _ s hs; exact Ens.pure hs
    | cons c l ih =>
      intro hl s hs
      rw [List.forIn_cons]
      refine Ens.bind (P := fun r => ∃ t, r = ForInStep.yield (s ++ t) ∧
        (factory.AuthorityFactory.create db c).get_crs_info_list = .ok t) ?_ ?_
      · refine Ens.bind (ens_map_error (ens_self _)) ?_
        intro t ht
        exact Ens.pure ⟨t, rfl, ht⟩
      · rintro _ ⟨t, rfl, ht⟩
        refine ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _ ?_
        intro i hi
        rcases Array.mem_append.1 hi with hi | hi
        · exact hs i hi
        · exact ⟨c, hl c List.mem_cons_self, t, ht, hi⟩
  refine Ens.bind (P := fun r => ∀ i ∈ r, ∃ a ∈ names, ∃ l,
      (factory.AuthorityFactory.create db a).get_crs_info_list = .ok l ∧ i ∈ l) ?_ ?_
  · rw [← Array.forIn_toList]
    exact key names.toList (fun a ha => Array.mem_toList_iff.1 ha) #[] (by simp)
  · intro r hr
    refine Ens.pure ?_
    intro i hi
    exact ⟨names, hn, hr i hi⟩

/-- The four numbers of `--bbox` are the west, south, east and north bounds, in this order; a text without exactly four of
them, or with one that is not finite, is refused. -/
theorem n5_parse_bbox (text : String) :
    Ens (parse_bbox (α := α) text) fun b => ∃ w s e n, Rs.split text (Rs.pChar ',') = #[w, s, e, n] ∧
      ∃ x y z t : α, Rs.parseF (Rs.trim w) = (.ok x : Except Unit α) ∧ Rs.parseF (Rs.trim s) = (.ok y : Except Unit α) ∧
        Rs.parseF (Rs.trim e) = (.ok z : Except Unit α) ∧ Rs.parseF (Rs.trim n) = (.ok t : Except Unit α) ∧
        b = model.BoundingBox.new x y z t ∧ Num.isFinite x = true ∧ Num.isFinite y = true ∧ Num.isFinite z = true ∧ Num.isFinite t = true := by
  unfold parse_bbox
  split
  · exact Ens.throw
  next h =>
  have h4 : (Rs.split text (Rs.pChar ',')).size = 4 := by
    simp only [ne_eq, not_not, Int.ofNat_eq_natCast] at h; omega
  obtain ⟨w, s, e, n, hq⟩ : ∃ w s e n, Rs.split text (Rs.pChar ',') = #[w, s, e, n] := by
    generalize Rs.split text (Rs.pChar ',') = q at h4
    obtain ⟨q⟩ := q
    match q, h4 with
    | [w, s, e, n], _ => exact ⟨w, s, e, n, rfl⟩
  rw [hq]
  intro b hb
  refine ⟨w, s, e, n, rfl, ?_⟩
  revert hb
  simp only [List.map_toArray, List.map_cons, List.map_nil, Rs.sequence, List.foldl_toArray, List.foldl_cons, List.foldl_nil]
  rcases (Rs.parseF (Rs.trim w) : Except Unit α) with - | x <;> rcases (Rs.parseF (Rs.trim s) : Except Unit α) with - | y <;>
    rcases (Rs.parseF (Rs.trim e) : Except Unit α) with - | z <;> rcases (Rs.parseF (Rs.trim n) : Except Unit α) with - | t <;>
    intro hb <;> try cases hb
  change (Rs.okOr (Option.filter (fun values : Array α => values.all fun value => Num.isFinite value) (some #[x, y, z, t]))
    ("Invalid value for option --bbox: " ++ text) >>= _) = _ at hb
  by_cases f : (#[x, y, z, t].all fun value => Num.isFinite value) = true
  · rw [show Rs.okOr (Option.filter (fun values : Array α => values.all fun value => Num.isFinite value) (some #[x, y, z, t]))
        ("Invalid value for option --bbox: " ++ text) = .ok #[x, y, z, t] by rw [Option.filter_some, ite_eq_left f]; rfl] at hb
    cases hb
    simp only [List.all_toArray, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at f
    exact ⟨x, y, z, t, rfl, rfl, rfl, rfl, rfl, f.1, f.2.1, f.2.2.1, f.2.2.2⟩
  · rw [show Rs.okOr (Option.filter (fun values : Array α => values.all fun value => Num.isFinite value) (some #[x, y, z, t]))
        ("Invalid value for option --bbox: " ++ text) = .error ("Invalid value for option --bbox: " ++ text) by rw [Option.filter_some, ite_eq_right f]; rfl] at hb
    cases hb

/-- A CRS has a box exactly when the database gives its four bounds. -/
theorem n5_crs_box (i : factory.CrsInfo α) :
    (crs_box i).isSome = true ↔ i.west_lon.isSome ∧ i.south_lat.isSome ∧ i.east_lon.isSome ∧ i.north_lat.isSome := by
  unfold crs_box
  cases i.west_lon <;> cases i.south_lat <;> cases i.east_lon <;> cases i.north_lat <;> simp [bind, Option.bind]

/-- The program fails exactly when it says why, and then it writes no answer; the warnings are those of the work, done or failed. -/
theorem n5_command (args : Array String) (c : Option Gen.context.Context) :
    let r := command (α := α) args c
    (r.status = .Success ↔ r.errors = #[]) ∧ (r.status = .Failure → r.output = "") ∧
      (r.status = .Success ↔ ∃ o, execute (α := α) args default c = .ok o) ∧
      r.warning_bytes = match execute (α := α) args default c with
        | .ok o => o.2.f0
        | .error e => e.2.f0 := by
  unfold command
  simp only [Id.run, pure]
  cases execute (α := α) args default c with
  | ok o => simp [Except.map, Except.mapError]
  | error e =>
    obtain ⟨e, w⟩ := e
    cases e <;> simp [Except.map, Except.mapError]

theorem id_loop {ι σ : Type} (P : σ → Prop) (l : List ι) (f : ι → σ → Id (ForInStep σ)) (s : σ) (h0 : P s)
    (step : ∀ i s, P s → P (Id.run (f i s)).value) : P (Id.run (forIn l s f)) := by
  induction l generalizing s with
  | nil => exact h0
  | cons i l ih =>
    rw [List.forIn_cons]
    have := step i s h0
    change P (Id.run (match Id.run (f i s) with | .done b => pure b | .yield b => forIn l b f))
    generalize Id.run (f i s) = r at this
    cases r with
    | done b => exact this
    | yield b => exact ih b this

/-- The warning of a deprecated object always starts so, whatever the database answers. -/
theorem n5_deprecation_notice (o : Obj) (db : Db) :
    ∃ t, deprecation_notice o db = "Warning: object is deprecated" ++ t := by
  unfold deprecation_notice
  split
  · split
    · split
      all_goals
        simp only [bind_pure]
        rw [← Array.forIn_toList]
        refine id_loop (fun r => ∃ t, r = "Warning: object is deprecated" ++ t) _ _ _ (by first | exact ⟨_, rfl⟩ | exact ⟨"", by simp⟩) ?_
        rintro i s ⟨t, rfl⟩
        dsimp only [Id.run]
        split
        · exact ⟨_, String.append_assoc⟩
        · exact ⟨t, rfl⟩
    · exact ⟨"", by simp [Id.run, pure]⟩
  · exact ⟨"", by simp [Id.run, pure]⟩

theorem ens_mem {ε ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → Ens (f i s) fun r => I r.value) : Ens (forIn l s f) I := by
  rw [← Array.forIn_toList]
  have step : ∀ i ∈ l.toList, ∀ s, I s → Ens (f i s) fun r => I r.value := fun i hi => step i (Array.mem_toList_iff.1 hi)
  generalize l.toList = l at step
  induction l generalizing s with
  | nil => exact Ens.pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine Ens.bind (step i List.mem_cons_self s h0) ?_
    rintro (b | b) hb
    · exact Ens.pure hb
    · exact ih b hb (fun j hj => step j (List.mem_cons_of_mem _ hj))

/-- The type searched for each kind of `-k`. -/
def typeOf : ObjectKind → factory.ObjectType
  | .Crs => .Crs
  | .Operation => .CoordinateOperation
  | .Ellipsoid => .Ellipsoid
  | .Datum => .Datum
  | .Ensemble => .DatumEnsemble

/-- The object a name gives is one of those the database finds for this name and the kind asked for, by the exact name or
by an approximate one. -/
theorem n5_named_object (db : Db) (text : String) (kind : ObjectKind) :
    Ens (named_object db text kind) fun o => ∃ mode l,
      (factory.AuthorityFactory.create db "").create_objects_from_name text #[typeOf kind] mode 10 = .ok l ∧ o ∈ l := by
  unfold named_object
  refine Ens.bind (P := fun r : Option Obj × Unit => ∀ o, r.1 = some o → ∃ mode l,
      (factory.AuthorityFactory.create db "").create_objects_from_name text #[typeOf kind] mode 10 = .ok l ∧ o ∈ l) ?_ ?_
  · refine Ens.array _ _ _ _ (by simp) ?_
    intro mode s hs
    refine Ens.bind (ens_map_error (ens_self _)) ?_
    intro l hl
    refine Ens.bind (ens_map_error (n5_settle _ _ _)) ?_
    intro r hr
    split
    · next o =>
      refine Ens.pure ?_
      rintro q ⟨⟩
      exact ⟨mode, l, by cases kind <;> exact hl, hr.1 o rfl⟩
    · exact Ens.pure (by simp [ForInStep.value])
  · rintro ⟨_ | o, _⟩ hr
    · exact Ens.throw
    · exact Ens.pure (hr o rfl)

/-- What `--list-crs` writes for a CRS. -/
def crsLine (i : factory.CrsInfo α) : String :=
  i.authority ++ ":" ++ i.code ++ " \"" ++ i.name ++ "\"" ++ (if i.deprecated = true then " [deprecated]" else "")

/-- Each line of `--list-crs` is that of a CRS the database lists for one of the authorities asked for, inside the area
asked for; a deprecated one is there only when the filter holds `allow_deprecated`. -/
theorem n5_list_crs (options : Options α) (filter : String) (db : Db) :
    Ens (list_crs options filter db) fun lines => ∃ sc, scope db options = .ok sc ∧ ∀ line ∈ lines,
      ∃ a ∈ (if options.authorities.isEmpty = true then #[""] else options.authorities), ∃ l i,
        crs_infos db a = .ok l ∧ i ∈ l ∧ line = crsLine i ∧
        Scope.admits sc i (options.spatial_test.getD default) = true ∧
        (i.deprecated = true → ∃ t ∈ Rs.split filter (Rs.pChar ','), Rs.lower t = "allow_deprecated") := by
  unfold list_crs
  refine Ens.bind (P := fun s : Bool × Array String => s.1 = true →
      ∃ t ∈ Rs.split filter (Rs.pChar ','), Rs.lower t = "allow_deprecated") ?_ ?_
  · refine ens_mem _ _ _ _ (by simp) ?_
    intro t ht s hs
    have ht := (Array.mem_filter.1 ht).1
    split
    · next e => exact Ens.pure (fun _ => ⟨t, ht, e⟩)
    all_goals first
      | exact Ens.pure hs
      | exact Ens.throw
  · intro s hs
    refine Ens.bind (ens_self _) ?_
    intro sc hsc
    refine Ens.bind (P := fun lines : Array String => ∀ line ∈ lines,
      ∃ a ∈ (if options.authorities.isEmpty = true then #[""] else options.authorities), ∃ l i,
        crs_infos db a = .ok l ∧ i ∈ l ∧ line = crsLine i ∧
        Scope.admits sc i (options.spatial_test.getD default) = true ∧
        (i.deprecated = true → ∃ t ∈ Rs.split filter (Rs.pChar ','), Rs.lower t = "allow_deprecated")) ?_ ?_
    · refine ens_mem _ _ _ _ (by simp) ?_
      intro a ha lines hl
      refine Ens.bind (ens_map_error (ens_self _)) ?_
      intro l hcl
      refine Ens.bind (P := fun lines : Array String => ∀ line ∈ lines,
        ∃ a ∈ (if options.authorities.isEmpty = true then #[""] else options.authorities), ∃ l i,
          crs_infos db a = .ok l ∧ i ∈ l ∧ line = crsLine i ∧
          Scope.admits sc i (options.spatial_test.getD default) = true ∧
          (i.deprecated = true → ∃ t ∈ Rs.split filter (Rs.pChar ','), Rs.lower t = "allow_deprecated")) ?_ ?_
      · refine ens_mem _ _ _ _ hl ?_
        intro i hi lines hl
        dsimp only
        split
        · exact Ens.pure hl
        next hd =>
        split
        · exact Ens.pure hl
        split
        · exact Ens.pure hl
        next hsa =>
        have dep : i.deprecated = true → s.1 = true := by
          intro e; by_contra c; exact hd ⟨e, c⟩
        have add : ∀ line, line = crsLine i → ∀ q ∈ lines.push line, ∃ a ∈ (if options.authorities.isEmpty = true then #[""] else options.authorities), ∃ l i,
          crs_infos db a = .ok l ∧ i ∈ l ∧ q = crsLine i ∧
          Scope.admits sc i (options.spatial_test.getD default) = true ∧
          (i.deprecated = true → ∃ t ∈ Rs.split filter (Rs.pChar ','), Rs.lower t = "allow_deprecated") := by
          rintro line rfl q hq
          rcases Array.mem_push.1 hq with hq | rfl
          · exact hl q hq
          · exact ⟨a, ha, l, i, hcl, hi, rfl, not_not.1 hsa, fun e => hs (dep e)⟩
        split
        · next e => exact Ens.pure (add _ (by simp [crsLine, e]))
        · next e => exact Ens.pure (add _ (by simp [crsLine, e]))
      · intro r hr
        exact Ens.pure hr
    · intro r hr
      exact Ens.pure ⟨sc, hsc, hr⟩

/-- An object a plain name gives is one the database finds for this name; found by an approximate name, its own name is
shorter than twice the text asked for. -/
theorem n5_search_default (db : Db) (text : String) :
    Ens (search_default db text) fun r => ∀ o, r = some o → ∃ types mode l,
      (factory.AuthorityFactory.create db "").create_objects_from_name text types mode 10 = .ok l ∧ o ∈ l ∧
        (mode = .Exact ∨ Rs.slen o.name < 2 * Rs.slen text) := by
  unfold search_default
  refine Ens.bind (P := fun r : Option (Option Obj) × Unit => ∀ x, r.1 = some x → ∀ o, x = some o → ∃ types mode l,
      (factory.AuthorityFactory.create db "").create_objects_from_name text types mode 10 = .ok l ∧ o ∈ l ∧
        (mode = .Exact ∨ Rs.slen o.name < 2 * Rs.slen text)) ?_ ?_
  · refine Ens.array _ _ _ _ (by simp) ?_
    intro pass s hs
    dsimp only
    refine Ens.bind (ens_map_error (ens_self _)) ?_
    intro l hl
    refine Ens.bind (n5_settle _ _ _) ?_
    intro r hr
    split
    · next o =>
      split
      · next c =>
        refine Ens.pure ?_
        rintro x ⟨⟩ q ⟨⟩
        refine ⟨_, _, l, hl, hr.1 o rfl, ?_⟩
        by_cases a : pass ≥ 2
        · right
          rcases c with c | c
          · exact absurd (by simpa using a) c
          · exact c
        · left; simp [a]
      · exact Ens.pure (by simp [ForInStep.value])
    · exact Ens.pure (by simp [ForInStep.value])
  · rintro ⟨_ | x, _⟩ hr
    · exact Ens.pure (by simp)
    · exact Ens.pure (hr x rfl)

/-- The area a list is limited to: `--bbox` first; without it and without `--area`, no limit; with `--area` alone, a box
from the database or the name given. -/
theorem n5_scope (db : Db) (options : Options α) :
    Ens (scope db options) fun sc =>
      (∀ b, options.bbox = some b → ∃ x, parse_bbox b = .ok x ∧ sc = .Extent (some x)) ∧
      (options.bbox = none → options.area = none → sc = .Anywhere) ∧
      (∀ a, options.bbox = none → options.area = some a → sc = .AreaName a ∨ ∃ d, sc = .Extent (model.ObjectDomain.bounding_box d)) := by
  unfold scope
  cases hb : options.bbox with
  | some b =>
    refine Ens.bind (ens_map_error (ens_self _)) ?_
    intro x hx
    exact Ens.pure ⟨by rintro _ ⟨⟩; exact ⟨x, hx, rfl⟩, by simp, by simp⟩
  | none =>
    cases ha : options.area with
    | none => exact Ens.pure ⟨by simp, fun _ _ => rfl, by simp⟩
    | some a =>
      have box : ∀ d, Ens (pure (.Extent (model.ObjectDomain.bounding_box d)) : Except Failure (Scope α)) fun sc =>
          (∀ b, (none : Option String) = some b → ∃ x, parse_bbox b = .ok x ∧ sc = .Extent (some x)) ∧
          ((none : Option String) = none → some a = none → sc = .Anywhere) ∧
          (∀ q, (none : Option String) = none → some a = some q → sc = .AreaName q ∨ ∃ d, sc = .Extent (model.ObjectDomain.bounding_box d)) :=
        fun d => Ens.pure ⟨by simp, by simp, fun _ _ _ => .inr ⟨d, rfl⟩⟩
      dsimp only
      repeat' first
        | exact Ens.throw
        | exact box _
        | exact Ens.pure ⟨by simp, by simp, by rintro _ - ⟨⟩; exact .inl rfl⟩
        | split
        | (refine Ens.any ?_; intro _)

/-- Grids are said to be missing only when one of those the operation needs is not there; when the search fails, a warning
says so. -/
theorem n5_missing_grids (o : model.CoordinateOperation α) (db : Db) (w : Warnings) :
    ((missing_grids o db w).1.isSome = true → ∃ l, o.grids_needed db .DiscardIfMissing = .ok l ∧
      ∃ g ∈ l, g.info.available = false) ∧
    (∀ e, o.grids_needed db .DiscardIfMissing = .error e → (missing_grids o db w).2.f0.size = w.f0.size + 1) := by
  unfold missing_grids
  cases h : o.grids_needed db .DiscardIfMissing with
  | error e => simp [Id.run, pure, Warnings.push]
  | ok l =>
    refine ⟨?_, by simp⟩
    dsimp only [Id.run, pure]
    split
    · next k =>
      intro _
      refine ⟨l, rfl, ?_⟩
      by_contra c
      push Not at c
      have : l.filter (fun g => !g.info.available) = #[] := by
        rw [Array.filter_eq_empty_iff]
        intro g hg; have := c g hg; simp_all
      rw [this] at k
      simp at k
    · simp

/-- An export that fails is never silent: it leaves one more warning, whatever the dialect. -/
theorem n5_output_block (d : Dialect) (header e : String) (options : Options α) (w : Warnings) :
    (output_block d header (.error e) options w).2.f0.size = w.f0.size + 1 := by
  unfold output_block
  cases d <;> simp [Id.run, pure, Warnings.push]

theorem throw_bind {ε β γ : Type} {e : ε} {k : β → Except ε γ} {Q : γ → Prop} :
    Ens ((throw e : Except ε β) >>= k) Q := by
  intro r h; cases h

set_option maxHeartbeats 1000000 in
/-- The epoch given for a side is the one used for it: no epoch in the text of the CRS ever takes its place. -/
theorem n5_load_side (db : Db) (side : Side) (options : Options α) (w : Warnings) (x : α)
    (h : (match side with | .Source => options.source_epoch | .Target => options.target_epoch) = some x) :
    Ens (load_side db side options w) fun r => r.1.2 = some x := by
  unfold load_side
  cases side
  all_goals
    dsimp only at h ⊢
    rw [h]
    repeat' first
      | with_reducible exact throw_bind
      | with_reducible exact Ens.pure rfl
      | exact absurd rfl (by assumption)
      | split
      | (with_reducible refine Ens.any ?_; intro _)

end ProjModel.N5Projinfo
