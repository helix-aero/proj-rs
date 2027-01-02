-- Written by formal/extract from src/projections/affine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.affine.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.affine.Affine.toStep {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.affine.Affine.forward' (α := α) self, inverse := Gen.projections.affine.Affine.inverse (α := α) self, input_kind := Gen.projections.affine.Affine.input_kind (α := α) self, output_kind := Gen.projections.affine.Affine.output_kind (α := α) self, distance_ellipsoid := Gen.projections.affine.Affine.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.affine.VertOffset.toStep {α : Type} [Num α] (self : (Gen.projections.affine.VertOffset α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.affine.VertOffset.forward (α := α) self, inverse := Gen.projections.affine.VertOffset.inverse (α := α) self, input_kind := Gen.projections.affine.VertOffset.input_kind (α := α) self, output_kind := Gen.projections.affine.VertOffset.output_kind (α := α) self, distance_ellipsoid := Gen.projections.affine.VertOffset.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.affine.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match name with
  | "affine" =>
    let t'2 ← (Gen.projections.affine.affine_from (α := α)) params frame
    return some (Gen.projections.affine.Affine.toStep (α := α) t'2)
  | "geogoffset" =>
    let t'4 ← (Gen.projections.affine.geogoffset_from (α := α)) params frame
    return some (Gen.projections.affine.Affine.toStep (α := α) t'4)
  | "vertoffset" =>
    let t'6 ← (Gen.projections.affine.vertoffset_from (α := α)) params frame
    return some (Gen.projections.affine.VertOffset.toStep (α := α) t'6)
  | _ =>
    return none

end ProjModel
