-- Written by formal/extract from src/projections/calcofi.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.calcofi.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.calcofi.Calcofi.toStep {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.calcofi.Calcofi.forward (α := α) self, inverse := Gen.projections.calcofi.Calcofi.inverse (α := α) self, input_kind := Gen.projections.calcofi.Calcofi.input_kind (α := α) self, output_kind := Gen.projections.calcofi.Calcofi.output_kind (α := α) self, distance_ellipsoid := Gen.projections.calcofi.Calcofi.distance_ellipsoid (α := α) self, unit_projection := Gen.projections.calcofi.Calcofi.unit_projection (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.calcofi.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  if name = "calcofi" then (.ok (some (Gen.projections.calcofi.Calcofi.toStep (α := α) ({ frame := frame } : (Gen.projections.calcofi.Calcofi α))))) else (.ok none)

end ProjModel
