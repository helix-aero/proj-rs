import ProjProofs.Iso.N3GrowEnds
import ProjModel.Gen.crs.s15

/-! # Everything an operation writes is added at the end, and what it opens is closed -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Grow
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.model LotC
open ProjModel.Gen.iso19111.transform_export

variable {α : Type} [Num α]

/-- `horizontal_grid_shift`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_horizontal_grid_shift (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow2 f) (horizontal_grid_shift operation source target f) := by
  unfold horizontal_grid_shift
  dsimp only
  generalize is_gtiff_method (α := α) operation.method'.name' = g
  generalize PipelineFormatter.grid_is_inverse (α := α) f = inv
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    generalize epsg_method_code (α := α) operation = c
    split
    · generalize (if Rs.eqIgnoreCase operation.method'.name' "CTABLE2" = true then METHOD_NTV2 (α := α) else 0) = code
      n3_walk
    · n3_walk
  · simp only [ite_true]
    n3_walk

/-- `grid_shift`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_grid_shift (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow2 f) (grid_shift operation source target f) := by
  unfold grid_shift
  n3_walk

/-- The six functions that call each other, all adding steps at the end and closing what they open. -/
structure Rec (r : Gen.crs.ignf_definition.Cycle α) : Prop where
  forward : ∀ o s t f, Good (Grow f) (r.part2.iso19111_transform_export_export_forward o s t f)
  steps : ∀ o f, Good (Grow f) (r.part2.iso19111_transform_export_export_operation_steps o f)
  based : ∀ o f, Good (Grow f) (r.part2.iso19111_transform_export_export_proj_based o f)
  velocity : ∀ o s t f, Good (Grow f) (r.part2.iso19111_transform_export_geographic3d_velocity_grid o s t f)
  transformation : ∀ o f, Good (Grow f) (r.part2.iso19111_model_Transformation_export_steps o f)
  chain : ∀ o f, Good (Grow f) (r.part2.iso19111_model_ConcatenatedOperation_export_steps o f)

/-- What is asked of a conversion, whose exporter is not one of the six. -/
def Conversions (α : Type) [Num α] : Prop := ∀ (c : Conversion α) f, Good (Grow f) (Conversion.export_steps c f)

section cycle
variable (r : Unit → Gen.crs.ignf_definition.Cycle α)

theorem velocity_once (o : Transformation α) (s t : Option (Crs α)) (f : PipelineFormatter) :
    Good (Grow f) (geographic3d_velocity_grid.once r o s t f) := by
  unfold geographic3d_velocity_grid.once
  n3_walk

theorem forward_once (h : ∀ o s t f, Good (Grow f) ((r ()).part2.iso19111_transform_export_geographic3d_velocity_grid o s t f)) (o : Transformation α) (s t : Option (Crs α)) (f : PipelineFormatter) :
    Good (Grow f) (export_forward.once r o s t f) := by
  unfold export_forward.once
  n3_walk

theorem transformation_once (h : ∀ o s t f, Good (Grow f) ((r ()).part2.iso19111_transform_export_export_forward o s t f)) (o : Transformation α) (f : PipelineFormatter) :
    Good (Grow f) (Transformation.export_steps.once r o f) := by
  unfold Transformation.export_steps.once
  n3_walk

theorem based_once (h : Rec (r ())) (o : ProjBased α) (f : PipelineFormatter) :
    Good (Grow f) (export_proj_based.once r o f) := by
  have := h.steps
  unfold export_proj_based.once
  n3_walk

theorem steps_once (c : Conversions α) (h : Rec (r ())) (o : CoordinateOperation α) (f : PipelineFormatter) :
    Good (Grow f) (export_operation_steps.once r o f) := by
  have := h.transformation
  have := h.chain
  unfold Conversions at c
  unfold export_operation_steps.once
  n3_walk

theorem chain_once (c : Conversions α) (h : Rec (r ())) (o : ConcatenatedOperation α) (f : PipelineFormatter) :
    Good (Grow f) (ConcatenatedOperation.export_steps.once r o f) := by
  have := h.transformation
  have := h.chain
  have := h.based
  unfold Conversions at c
  unfold ConcatenatedOperation.export_steps.once
  dsimp only
  split
  · n3_walk
  · split <;>
    · refine Good.bind fun g e => ?_
      have := (Good.loop _ _ _ (by intro s f; n3_walk)).out g e
      clear e
      n3_walk

end cycle

theorem all (c : Conversions α) : ∀ n, Rec (Gen.crs.ignf_definition.deep (α := α) n ())
  | 0 => ⟨fun _ _ _ _ => Good.err, fun _ _ => Good.err, fun _ _ => Good.err, fun _ _ _ _ => Good.err, fun _ _ => Good.err, fun _ _ => Good.err⟩
  | n + 1 => ⟨forward_once _ (all c n).velocity, steps_once _ c (all c n), based_once _ (all c n), velocity_once _, transformation_once _ (all c n).forward,
      chain_once _ c (all c n)⟩

theorem all_forward : ∀ n, (∀ o s t f, Good (Grow f) ((Gen.crs.ignf_definition.deep (α := α) n ()).part2.iso19111_transform_export_geographic3d_velocity_grid o s t f))
    ∧ ∀ o s t f, Good (Grow f) ((Gen.crs.ignf_definition.deep (α := α) n ()).part2.iso19111_transform_export_export_forward o s t f)
  | 0 => ⟨fun _ _ _ _ => Good.err, fun _ _ _ _ => Good.err⟩
  | n + 1 => ⟨velocity_once _, forward_once _ (all_forward n).1⟩

end ProjModel.N3Grow
