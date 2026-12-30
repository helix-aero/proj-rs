import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the operations tried between two CRSs, whatever the functions they call answer -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Ops

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private def Q1Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

private theorem q1bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Q1Ok P (k v)) : Q1Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

private theorem q1pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1ok {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Except.ok v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1throw {ε β : Type} {P : β → Prop} {e : ε} : Q1Ok P (throw e : Except ε β) := by
  intro w hw; cases hw

private theorem q1ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Q1Ok P x) (h2 : ¬ c → Q1Ok P y) :
    Q1Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Q1Ok (fun t => match t with | .done s => P s | .yield s => P s) (f x s)) : Q1Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  have := step _ (Array.getElem_mem hi) s hs t ht
  cases t <;> exact this

private theorem q1loopI {β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → (match f x s with | .done s => P s | .yield s => P s)) : P (Id.run (forIn a init f)) := by
  refine LotC.array_inv a init f (fun _ => P) P h0 (fun _ h => h) ?_
  intro i hi s hs
  have := step _ (Array.getElem_mem hi) s hs
  cases h : f a[i] s with
  | done s' => rw [h] at this; exact Or.inl ⟨s', rfl, this⟩
  | yield s' => rw [h] at this; exact Or.inr ⟨s', rfl, this⟩

private theorem q1map_error {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

private theorem q1map {ε β γ : Type} {f : β → γ} {x : Except ε β} {v : γ} (h : Except.map f x = .ok v) : ∃ b, x = .ok b ∧ v = f b := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem q1find {ε β γ : Type} {Q : γ → Prop} (a : Array β) (f : β → Option γ × Unit → Except ε (ForInStep (Option γ × Unit)))
    (step : ∀ x ∈ a, Q1Ok (fun t => match t with | .done s => ∀ r, s.1 = some r → Q r | .yield s => s.1 = none) (f x (none, ()))) :
    Q1Ok (fun s : Option γ × Unit => ∀ r, s.1 = some r → Q r) (forIn a (none, ()) f) := by
  intro v hv
  refine LotC.array_inv_e a _ v f (fun _ s => s.1 = none) (fun s => ∀ r, s.1 = some r → Q r) rfl (fun s h r e => by rw [h] at e; cases e) ?_ hv
  intro i hi s t hs ht
  obtain ⟨o, u⟩ := s
  cases (show o = none from hs)
  have := step _ (Array.getElem_mem hi) t ht
  cases t <;> exact this

private theorem q1if {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : β} (h1 : c → P x) (h2 : ¬ c → P y) : P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1weaken {ε β : Type} {P Q : β → Prop} {x : Except ε β} (h : Q1Ok P x) (imp : ∀ v, P v → Q v) : Q1Ok Q x :=
  fun v hv => imp v (h v hv)

private theorem q1bindI {β γ : Type} {Q : γ → Prop} (P : β → Prop) {x : Id β} {k : β → Id γ} (h : P (Id.run x)) (hk : ∀ s, P s → Q (Id.run (k s))) :
    Q (Id.run (x >>= k)) := hk _ h

section any
variable {α : Type} [Num α]

/-- Two CRSs whose PROJ texts already say an operation have this operation and no other: the registry is not asked. -/
theorem q1_create_candidates_at (r : Unit → Gen.crs.ignf_definition.Cycle α) (s : CoordinateOperationFactory) (source target : Crs α) (epochs : Epochs α)
    (context : CoordinateOperationContext α) :
    (∀ o, projstring.operation_from_proj_extensions source target = .ok (some o) → CoordinateOperationFactory.create_candidates_at.once r s source target epochs context = .ok #[o])
      ∧ (∀ e, projstring.operation_from_proj_extensions source target = .error e → CoordinateOperationFactory.create_candidates_at.once r s source target epochs context = .error e) := by
  constructor <;> intro x h <;> unfold CoordinateOperationFactory.create_candidates_at.once <;> rw [h] <;> rfl

/-- The candidates at two epochs are those of the motions of the registry when the epochs differ and it has some; at one epoch, or without them, they
are those of the usual search. -/
theorem q1_candidates_at_epochs (r : Unit → Gen.crs.ignf_definition.Cycle α) (s : CoordinateOperationFactory) (source target : Crs α) (epochs : Epochs α)
    (context : CoordinateOperationContext α) :
    ∀ l, CoordinateOperationFactory.candidates_at_epochs.once r s source epochs target context = .ok l →
      (∃ a b, epochs.differing = some (a, b) ∧ (r ()).part1.iso19111_factory_CoordinateOperationFactory_point_motion_from_database s source a target b context = .ok (some l))
        ∨ (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at s source target epochs context = .ok l := by
  intro l h
  unfold CoordinateOperationFactory.candidates_at_epochs.once at h
  cases hd : epochs.differing with
  | none => rw [hd] at h; exact Or.inr h
  | some p =>
    obtain ⟨a, b⟩ := p
    rw [hd] at h
    obtain ⟨o, ho, h⟩ := LotC.bind_eq_ok h
    cases o with
    | none => exact Or.inr h
    | some found => cases h; exact Or.inl ⟨a, b, rfl, ho⟩

/-- An ensemble step is tried only from a CRS with an ensemble to one without, or back: never between two ensembles, never on the same datum, and
never towards a member of the ensemble. -/
theorem q1_ensemble_to_other_geodetic (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α) :
    (ensemble_step_applies source target context = true → ((ensemble_of source).isSome = true ↔ (ensemble_of target).isSome = false)
        ∧ equiv.same_geodetic_datum source target = false ∧ ((ensemble_of source).isSome = true → member_of_ensemble target source = false)
        ∧ ((ensemble_of target).isSome = true → member_of_ensemble source target = false))
      ∧ (ensemble_of source = none → ensemble_to_other_geodetic.once r source target context = .ok #[])
      ∧ (target.domains = #[] → ensemble_to_other_geodetic.once r source target context = .ok #[]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold ensemble_step_applies at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨_, a⟩, b⟩, c⟩, d⟩, _⟩, _⟩ := h
    refine ⟨?_, b, fun e => ?_, fun e => ?_⟩
    · cases h1 : (ensemble_of source).isSome <;> cases h2 : (ensemble_of target).isSome <;> simp_all
    · rcases c with c | c
      · rw [e] at c; cases c
      · exact c
    · rcases d with d | d
      · rw [e] at d; cases d
      · exact d
  · intro h
    unfold ensemble_to_other_geodetic.once
    rw [h]; rfl
  · intro h
    unfold ensemble_to_other_geodetic.once
    rw [h]
    cases ensemble_of source <;> rfl

/-- The way through a geocentric CRS is not taken on the same datum, nor between two CRSs that are not one geocentric and one geographic; the
registry gives nothing when it is not to be used, and a CRS that is not geodetic has no motion. -/
theorem q1_refusals (r : Unit → Gen.crs.ignf_definition.Cycle α) (s : CoordinateOperationFactory) (source target : Crs α) (rule : geodetic_ops.BallparkRule)
    (context : CoordinateOperationContext α) :
    (rule.same_datum (α := α) = true → CoordinateOperationFactory.geographic_geocentric_pivot.once r s source target rule context = .ok none
        ∧ ballpark_operations.once r source target rule = #[])
      ∧ (geographic_of source = none → geographic_of target = none → CoordinateOperationFactory.geographic_geocentric_pivot.once r s source target rule context = .ok none
        ∧ CoordinateOperationFactory.forced_geodetic_operations.once r s source target context = .ok ((r ()).part1.iso19111_factory_forced_ballpark_operations source target))
      ∧ (context.registry ≠ .Database → CoordinateOperationFactory.registry_operations.once r s source target context = .ok #[])
      ∧ (geodetic_of_crs source = none → point_motion_candidates.once r source context = .ok #[]) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun a b => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · unfold CoordinateOperationFactory.geographic_geocentric_pivot.once
    rw [ite_eq_left h]; rfl
  · unfold ballpark_operations.once
    rw [ite_eq_left h]; rfl
  · unfold CoordinateOperationFactory.geographic_geocentric_pivot.once
    simp only [a, b, Option.isSome_none, Bool.false_eq_true, false_and, and_false, or_self, not_false_eq_true, ite_true]
    split <;> rfl
  · unfold CoordinateOperationFactory.forced_geodetic_operations.once
    simp only [a, b, Option.isSome_none, Bool.false_eq_true, false_and, and_false, or_self, not_false_eq_true, ite_true, ite_false]
    rfl
  · unfold CoordinateOperationFactory.registry_operations.once
    rw [ite_eq_left h]; rfl
  · unfold point_motion_candidates.once
    rw [h]; rfl

/-- The vertical ballpark only comes after the operations found, which all stay in their order: one more at most, and none when there is already one. -/
theorem q1_append_vertical_ballpark (r : Unit → Gen.crs.ignf_definition.Cycle α) (found : Array (CoordinateOperation α)) (source target : Crs α)
    (context : CoordinateOperationContext α) :
    (∃ more, append_vertical_ballpark.once r found source target context = found ++ more ∧ more.size ≤ 1 ∧ ∀ o ∈ more, compound.vertical_geog_synthesized source target = some o)
      ∧ (found.any compound.is_synthesized_ballpark = true → append_vertical_ballpark.once r found source target context = found) := by
  constructor
  · unfold append_vertical_ballpark.once
    refine q1if (P := fun x : Id (Array (CoordinateOperation α)) => ∃ more, Id.run x = found ++ more ∧ more.size ≤ 1 ∧ ∀ o ∈ more, compound.vertical_geog_synthesized source target = some o)
      (fun _ => ⟨(compound.vertical_geog_synthesized source target).toArray, rfl, ?_, ?_⟩) (fun _ => ⟨#[], (Array.append_empty).symm, by simp, fun o ho => absurd ho (by simp)⟩)
    · cases compound.vertical_geog_synthesized source target <;> simp
    · intro o ho
      cases h : compound.vertical_geog_synthesized source target <;> rw [h] at ho <;> simp at ho
      rw [ho]
  · intro h
    unfold append_vertical_ballpark.once
    simp only [h, not_true_eq_false, and_false, false_and, ite_false]; rfl

/-- Giving a height to an operation keeps its kind: a conversion is not touched, a transformation keeps its method, its parameters and its
accuracy, and a chain keeps the number of its steps and the direction of each. -/
theorem q1_promote_operation_to_3d (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) :
    (∀ c, promote_operation_to_3d.once r (.Conversion c) db = .Conversion c)
      ∧ (∀ t, ∃ t', promote_operation_to_3d.once r (.Transformation t) db = .Transformation t' ∧ t'.method = t.method ∧ t'.parameters = t.parameters
        ∧ t'.accuracy = t.accuracy ∧ t'.identified = t.identified ∧ (t.source = none ↔ t'.source = none) ∧ (t.target = none ↔ t'.target = none))
      ∧ (∀ c, ∃ c', promote_operation_to_3d.once r (.Concatenated c) db = .Concatenated c' ∧ c'.steps.map (·.reverse) = c.steps.map (·.reverse)
        ∧ c'.identified = c.identified) := by
  refine ⟨fun c => rfl, fun t => ⟨_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, fun c => ⟨_, rfl, ?_, rfl⟩⟩
  · cases h : t.source <;> simp [h]
  · cases h : t.target <;> simp [h]
  · simp [Array.map_map, Function.comp_def]

/-- Only a geographic CRS gets a third axis: any other is given back as it is. -/
theorem q1_promote_crs_to_3d (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (c : Crs α) (h : geographic_of c = none) :
    promote_crs_to_3d.once r c db = c := by
  unfold promote_crs_to_3d.once
  split
  · cases h
  · cases h
  · rfl

/-- What is loaded for a row is of the kind of its table: a frame or an ensemble for a table of datums, a CRS for a table of CRSs, an operation for a
table of operations; an ensemble comes from the table of the geodetic datums without a filter only when no kind is asked for, or when ensembles are. -/
theorem q1_load_named (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (row : NameRow) (types : Array ObjectType) (table filter : String)
    (ht : (Rs.splitOnce row.table (Rs.pChar ':')).getD (row.table, "") = (table, filter)) :
    ∀ o, load_named.once r f row types = .ok o → match o with
      | .PrimeMeridian m => table = "prime_meridian" ∧ f.create_prime_meridian row.code = .ok m
      | .Ellipsoid e => table = "ellipsoid" ∧ f.create_ellipsoid row.code = .ok e
      | .Datum (.Geodetic d) => table = "geodetic_datum" ∧ f.create_geodetic_datum row.code = .ok d
      | .Datum (.Vertical d) => table = "vertical_datum" ∧ f.create_vertical_datum row.code = .ok d
      | .Datum (.Engineering d) => table = "engineering_datum" ∧ f.create_engineering_datum row.code = .ok d
      | .DatumEnsemble e => (table = "geodetic_datum" ∨ table = "vertical_datum") ∧ f.create_datum_ensemble row.code = .ok e
          ∧ (filter = "ensemble" ∨ types = #[] ∨ ObjectType.DatumEnsemble ∈ types)
      | .Crs c => table ∈ ["geodetic_crs", "projected_crs", "vertical_crs", "compound_crs", "engineering_crs", "derived_projected_crs"]
          ∧ (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system f row.code = .ok c
      | .Operation _ => table ∈ ["conversion", "helmert_transformation", "grid_transformation", "other_transformation", "concatenated_operation"]
      | .Extent _ | .Unit _ => False := by
  show Q1Ok _ _
  unfold load_named.once
  rw [ht]
  dsimp only
  clear ht
  repeat' first
    | exact q1bind fun _ h => by cases h
    | (refine q1bind fun x hx => q1pure ?_; simp_all; done)
    | (refine q1pure ?_; simp_all; done)
    | split

end any

/-- Over the reals, an accuracy of zero asks for nothing; any other keeps exactly the operations whose accuracy is known and not worse. -/
theorem q1_accuracy_allowed (r : Unit → Gen.crs.ignf_definition.Cycle ℝ) (o : CoordinateOperation ℝ) (desired : ℝ) :
    accuracy_allowed.once r o desired = true ↔ desired = 0 ∨ (0 ≤ (r ()).part0.iso19111_compound_get_accuracy o ∧ (r ()).part0.iso19111_compound_get_accuracy o ≤ desired) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold accuracy_allowed.once
  rw [z]
  by_cases h : desired = 0
  · rw [ite_eq_left (show Num.eq desired (0 : ℝ) from h)]
    exact iff_of_true rfl (Or.inl h)
  · rw [ite_eq_right (show ¬ Num.eq desired (0 : ℝ) from h)]
    show (decide _ && decide _) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨Or.inr, fun k => k.resolve_left h⟩

/-- Over the reals, a result is perfect exactly when one of the operations kept under strict containment has an accuracy of zero. -/
theorem q1_has_perfect_accuracy_result (r : Unit → Gen.crs.ignf_definition.Cycle ℝ) (l : Array (CoordinateOperation ℝ)) (context : CoordinateOperationContext ℝ)
    (a b : Option (ObjectDomain ℝ)) :
    has_perfect_accuracy_result.once r l context a b = true ↔ ∃ i ∈ ((r ()).part1.iso19111_factory_filtered_indices l { context with spatial_criterion := .StrictContainment }
        (SortExtents.new { context with spatial_criterion := .StrictContainment } a b)).1, (r ()).part0.iso19111_compound_get_accuracy (Rs.idx l i) = 0 := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold has_perfect_accuracy_result.once
  show Array.any _ _ = true ↔ _
  rw [Array.any_eq_true']
  simp only [z, decide_eq_true_eq]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  simp [Num.eq]

end ProjModel.Q1Ops
