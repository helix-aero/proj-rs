import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the legs of a pivot given a height, and a perfect result of the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.R1Pivot

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem r1perfect (n : ℕ) (l : Array (CoordinateOperation α)) (source target : Crs α) (context : CoordinateOperationContext α) :
    ends_with_perfect_registry_result.once (Gen.crs.ignf_definition.deep (n + 3)) l source target context
      = (filtered_indices.once (Gen.crs.ignf_definition.deep (n + 1)) l { context with spatial_criterion := .StrictContainment }
        (sort_extents { context with spatial_criterion := .StrictContainment } source target)).1.any
        (fun i => decide (Num.eq (compound.get_accuracy.once (Gen.crs.ignf_definition.deep (n + 1)) (Rs.idx l i)) (0.0 : α))) := by
  show has_perfect_accuracy_result.once (Gen.crs.ignf_definition.deep (n + 2)) l context (crs_extents_of context source target).1 (crs_extents_of context source target).2 = _
  rfl

private theorem r1chain (n : ℕ) (db : DatabaseContext α) (c : ConcatenatedOperation α) (h : c.proj_based = none) :
    promote_pivot_operation_to_3d.once (Gen.crs.ignf_definition.deep (n + 2)) (.Concatenated c) db
      = (let steps := compound.kept_steps (c.steps.map fun step => promote_operation_to_3d.once (Gen.crs.ignf_definition.deep (n + 1)) step.oriented_operation db)
        compound.chain.once (Gen.crs.ignf_definition.deep n) steps ((derived.joint_extent steps).join)) := by
  unfold promote_pivot_operation_to_3d.once
  have : c.proj_based.isNone = true := by rw [h]; rfl
  dsimp only
  rw [ite_eq_left this]
  rfl

private theorem r1other (n : ℕ) (db : DatabaseContext α) (c : ConcatenatedOperation α) (h : c.proj_based.isSome) :
    promote_pivot_operation_to_3d.once (Gen.crs.ignf_definition.deep (n + 1)) (.Concatenated c) db
      = promote_operation_to_3d.once (Gen.crs.ignf_definition.deep n) (.Concatenated c) db := by
  unfold promote_pivot_operation_to_3d.once
  have : ¬ c.proj_based.isNone = true := by cases k : c.proj_based <;> simp_all
  dsimp only
  rw [ite_eq_right this]
  rfl

/-- A leg of a pivot given a height: a conversion is not touched, a transformation keeps its method, its parameters and its accuracy, a chain written as
a PROJ text keeps its name, this text and the number and the direction of its steps. Any other chain is made again from its steps, each one
read in its direction and given a height: when more than one is left after the useless ones went, they are the steps of the result. -/
theorem r1_promote_pivot_operation_to_3d (db : DatabaseContext α) :
    (∀ c, promote_pivot_operation_to_3d (.Conversion c) db = .Conversion c)
      ∧ (∀ t, ∃ t', promote_pivot_operation_to_3d (.Transformation t) db = .Transformation t' ∧ t'.method = t.method ∧ t'.parameters = t.parameters
        ∧ t'.accuracy = t.accuracy ∧ t'.identified = t.identified)
      ∧ (∀ c, c.proj_based.isSome → ∃ c', promote_pivot_operation_to_3d (.Concatenated c) db = .Concatenated c' ∧ c'.identified = c.identified
        ∧ c'.proj_based = c.proj_based ∧ c'.steps.map (·.reverse) = c.steps.map (·.reverse))
      ∧ ∀ c, c.proj_based = none →
        let steps := compound.kept_steps (c.steps.map fun step => promote_operation_to_3d.once (Gen.crs.ignf_definition.deep 999999) step.oriented_operation db)
        (steps.size = 1 → promote_pivot_operation_to_3d (.Concatenated c) db = Rs.idx steps 0)
          ∧ (steps.size ≠ 1 → ∃ c', promote_pivot_operation_to_3d (.Concatenated c) db = .Concatenated c' ∧ c'.steps.map (·.operation) = steps
            ∧ (∀ s ∈ c'.steps, s.reverse = false) ∧ c'.proj_based = none) := by
  refine ⟨fun c => rfl, fun t => ⟨_, rfl, rfl, rfl, rfl, rfl⟩, fun c h => ?_, fun c h => ?_⟩
  · have e : promote_pivot_operation_to_3d (.Concatenated c) db = _ := r1other 999999 db c h
    rw [e]
    exact ⟨_, rfl, rfl, rfl, by simp [Array.map_map, Function.comp_def]⟩
  · extract_lets steps
    have e : promote_pivot_operation_to_3d (.Concatenated c) db = _ := r1chain 999998 db c h
    rw [e]
    unfold compound.chain.once
    constructor
    · intro one
      dsimp only
      rw [ite_eq_left one]; rfl
    · intro many
      dsimp only
      rw [ite_eq_right many]
      refine ⟨_, rfl, ?_, ?_, rfl⟩
      · simp only [Array.map_map, Function.comp_def, Array.map_id']; rfl
      · intro s hs
        obtain ⟨o, _, rfl⟩ := Array.mem_map.mp hs
        rfl

/-- Over the reals, the registry has already given a perfect result exactly when one of the operations kept under strict containment, in the area of the
two CRSs, is exact: a conversion always is, a transformation only when its accuracy is written and is zero, a chain when its accuracy is
zero, or that of its steps when it has none of its own. -/
theorem r1_ends_with_perfect_registry_result (l : Array (CoordinateOperation ℝ)) (source target : Crs ℝ) (context : CoordinateOperationContext ℝ) :
    let strict := { context with spatial_criterion := .StrictContainment }
    ends_with_perfect_registry_result l source target context = true
      ↔ ∃ i ∈ (filtered_indices.once (Gen.crs.ignf_definition.deep 999998) l strict (sort_extents strict source target)).1, match Rs.idx l i with
        | .Conversion _ => True
        | .Transformation t => t.accuracy = some 0
        | .Concatenated c => c.accuracy = some 0 ∨ (c.accuracy = none
            ∧ compound.get_accuracy_of_steps.once (Gen.crs.ignf_definition.deep 999997) (c.steps.map fun step => step.operation) = 0) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (-1.0 : ℝ) = -1 := by norm_num
  extract_lets strict
  have e : ends_with_perfect_registry_result l source target context = _ := r1perfect 999997 l source target context
  rw [e, Array.any_eq_true']
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [decide_eq_true_eq, z]
  show compound.get_accuracy.once (Gen.crs.ignf_definition.deep (999997 + 1)) (Rs.idx l i) = 0 ↔ _
  unfold compound.get_accuracy.once
  rcases Rs.idx l i with c | t | c
  · simp [z]
  · cases h : t.accuracy with
    | none => simp [CoordinateOperation.accuracy, Transformation.accuracy', h, o]
    | some a => simp [CoordinateOperation.accuracy, Transformation.accuracy', h]
  · cases h : c.accuracy with
    | none => simp [CoordinateOperation.accuracy, ConcatenatedOperation.accuracy', h]; rfl
    | some a => simp [CoordinateOperation.accuracy, ConcatenatedOperation.accuracy', h]

end ProjModel.R1Pivot
