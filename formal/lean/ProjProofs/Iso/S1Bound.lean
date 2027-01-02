import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # The search behind a bound CRS, and the steps put one after the other -/

set_option linter.unusedVariables false

namespace ProjModel.S1Bound

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

/-- The operations behind a bound CRS are, whole and in their order, those of the general search between the same two CRS; the search is
limited by the authority and by the area given, and by nothing else: ballpark allowed, superseded operations left out, no accuracy
asked, no intermediate CRS imposed. A refusal of the search is given as it is. -/
theorem s1_candidate_operations (db : DatabaseContext α) (s t : Crs α) (authority : String) (area : Option (ObjectDomain α)) :
    ∃ x : CoordinateOperationContext α,
      bound.candidate_operations db s t authority area
        = CoordinateOperationFactory.create_operations.once (Gen.crs.ignf_definition.deep 999999) ⟨⟩ s t x ∧
      x.db = db ∧ x.authority = canonical_authority (α := α) authority ∧ x.area_of_interest = area ∧
      x.ballpark = .Allow ∧ x.superseded = .Discard ∧ x.desired_accuracy = 0.0 ∧ x.intermediates = #[] ∧ x.intermediate_use = .Allow ∧
      x.spatial_criterion = default ∧ x.crs_extent_use = default ∧ x.grid_availability = default ∧ x.registry = default ∧
      x.inherited_extents = none ∧ x.guards = 0 ∧ x.grid_names = .Proj := by
  refine ⟨{ CoordinateOperationContext.create db authority with area_of_interest := area }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold bound.candidate_operations
  have e (n : ℕ) : ((Gen.crs.ignf_definition.deep (α := α) (n + 1)) ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations
      = CoordinateOperationFactory.create_operations.once (Gen.crs.ignf_definition.deep (α := α) n) := rfl
  rw [show Rs.loopFuel = 999999 + 1 from rfl]
  generalize 999999 = n
  unfold bound.candidate_operations.once
  simp only [e]
  rfl

theorem s1_metadata (operations : Array (CoordinateOperation α)) (x : CoordinateOperationContext α) :
    bound_ops.concatenate operations x
      = if (derived.joint_extent (compound.kept_steps operations)).isNone = true ∧ x.disallows_empty_intersection = true then none
        else some (compound.chain.once (Gen.crs.ignf_definition.deep 999998) (compound.kept_steps operations)
          (derived.joint_extent (compound.kept_steps operations)).join) := by
  unfold bound_ops.concatenate
  have e (n : ℕ) : ((Gen.crs.ignf_definition.deep (α := α) (n + 1)) ()).part0.iso19111_compound_compute_metadata
      = compound.compute_metadata.once (Gen.crs.ignf_definition.deep (α := α) n) := rfl
  have e' (n : ℕ) : ((Gen.crs.ignf_definition.deep (α := α) (n + 1)) ()).part0.iso19111_compound_chain
      = compound.chain.once (Gen.crs.ignf_definition.deep (α := α) n) := rfl
  rw [show Rs.loopFuel = 999998 + 1 + 1 from rfl]
  generalize 999998 = n
  unfold bound_ops.concatenate.once
  rw [e]
  unfold compound.compute_metadata.once
  rw [e']
  rfl

/-- `concatenate`, for every list of operations. It answers nothing exactly when the extents of the steps kept do not meet and the context does not
ignore the extents of the CRS. Otherwise: one step alone is given back as it is; several make one operation whose steps are those kept, in their
order and none reversed, named by their names joined with ` + `, from the source of the first to the target of the last, over the common
extent of all, without version nor epoch. -/
theorem s1_concatenate (operations : Array (CoordinateOperation α)) (x : CoordinateOperationContext α) :
    let steps := compound.kept_steps operations
    (bound_ops.concatenate operations x = none ↔ derived.joint_extent steps = none ∧ x.crs_extent_use ≠ .Ignore) ∧
    (∀ o, bound_ops.concatenate operations x = some o →
      (steps.size = 1 → steps = #[o]) ∧
      (steps.size ≠ 1 → ∃ c : ConcatenatedOperation α, o = .Concatenated c ∧
        c.steps = steps.map (fun s => ⟨s, false⟩) ∧ c.identified.name = Rs.join (steps.map CoordinateOperation.name) " + " ∧
        c.identified.domains = (derived.joint_extent steps).join.toArray ∧ c.identified.identifiers = #[] ∧
        c.source = steps[0]?.bind bound_ops.operation_source ∧ c.target = steps.back?.bind bound_ops.operation_target ∧
        c.interpolation = buildop.concatenation_interpolation steps ∧ c.computed_name = true ∧ c.accuracy_text = none ∧ c.version = none ∧
        c.source_epoch = none ∧ c.target_epoch = none ∧ c.proj_based = none)) := by
  intro steps
  rw [s1_metadata]
  have dis : x.disallows_empty_intersection = true ↔ x.crs_extent_use ≠ .Ignore := by
    unfold CoordinateOperationContext.disallows_empty_intersection
    cases x.crs_extent_use <;> simp
  constructor
  · rw [← dis]
    by_cases h : (derived.joint_extent steps).isNone = true ∧ x.disallows_empty_intersection = true
    · rw [ite_eq_left h]; simpa using h
    · rw [ite_eq_right h]; simpa using h
  · intro o h
    by_cases k : (derived.joint_extent steps).isNone = true ∧ x.disallows_empty_intersection = true
    · rw [ite_eq_left k] at h; cases h
    · rw [ite_eq_right k] at h
      injection h with h
      generalize (Gen.crs.ignf_definition.deep (α := α) 999998) = r at h
      unfold compound.chain.once at h
      dsimp only [Id.run, pure] at h
      constructor
      · intro one
        rw [ite_eq_left one] at h
        obtain ⟨a, ha⟩ := Array.size_eq_one_iff.mp one
        rw [ha]
        change Rs.idx steps 0 = o at h
        rw [ha] at h
        rw [← h]; rfl
      · intro many
        rw [ite_eq_right many] at h
        refine ⟨_, h.symm, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact Option.map_id' ..
        · exact Option.map_id' ..
        · exact Option.map_id' ..

/-- One operation alone comes back as it is, whatever the context. -/
theorem s1_concatenate_one (o : CoordinateOperation α) (x : CoordinateOperationContext α) : bound_ops.concatenate #[o] x = some o := by
  rw [s1_metadata, show compound.kept_steps #[o] = #[o] from rfl]
  have : (derived.joint_extent #[o]).isNone = false := by
    unfold derived.joint_extent
    have : #[o].filterMap operation_extent = (operation_extent o).toArray := by
      rw [List.filterMap_toArray]
      cases h : operation_extent o <;> simp [h]
    rw [this]
    cases operation_extent o <;> rfl
  rw [ite_eq_right (by rw [this]; simp)]
  rfl

end ProjModel.S1Bound
