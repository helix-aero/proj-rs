-- Written by formal/extract from src/projections/s2.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.s2.s00
import ProjModel.Gen.projections.s2.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.s2.S2.toStep {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.s2.S2.forward (α := α) self, inverse := Gen.projections.s2.S2.inverse (α := α) self, input_kind := Gen.projections.s2.S2.input_kind (α := α) self, output_kind := Gen.projections.s2.S2.output_kind (α := α) self, distance_ellipsoid := Gen.projections.s2.S2.distance_ellipsoid (α := α) self, unit_projection := Gen.projections.s2.S2.unit_projection (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.s2.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "s2" then
    return none
  let mut t'1 : Gen.projections.s2.Uv := default
  match Gen.engine.Params.text (α := α) params "UVtoST" with
  | none | some "quadratic" =>
    t'1 := Gen.projections.s2.Uv.Quadratic
  | some "linear" =>
    t'1 := Gen.projections.s2.Uv.Linear
  | some "tangent" =>
    t'1 := Gen.projections.s2.Uv.Tangent
  | some "none" =>
    t'1 := Gen.projections.s2.Uv.None
  | some _ =>
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for s2 parameter: should be linear, quadratic, tangent, or none.")
  let uv := t'1
  return some (Gen.projections.s2.S2.toStep (α := α) ({ face := (Gen.projections.s2.face_from_origin (α := α)) frame.phi0 frame.lam0, frame := frame, uv := uv } : (Gen.projections.s2.S2 α)))

end ProjModel
