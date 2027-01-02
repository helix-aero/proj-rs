-- Written by formal/extract from src/projections/conversions.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.conversions.s00
import ProjModel.Gen.projections.conversions.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.conversions.Noop.toStep {α : Type} [Num α] (self : Gen.projections.conversions.Noop) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.conversions.Noop.forward (α := α) self, inverse := Gen.projections.conversions.Noop.inverse (α := α) self, input_kind := Gen.projections.conversions.Noop.input_kind (α := α) self, output_kind := Gen.projections.conversions.Noop.output_kind (α := α) self, distance_ellipsoid := Gen.projections.conversions.Noop.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.conversions.PushPop.toStep {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.conversions.PushPop.forward (α := α) self, inverse := Gen.projections.conversions.PushPop.inverse (α := α) self, input_kind := Gen.projections.conversions.PushPop.input_kind (α := α) self, output_kind := Gen.projections.conversions.PushPop.output_kind (α := α) self, distance_ellipsoid := Gen.projections.conversions.PushPop.distance_ellipsoid (α := α) self, needs_pipeline_stack := Gen.projections.conversions.PushPop.needs_pipeline_stack (α := α) self, stack_op := Gen.projections.conversions.PushPop.stack_op (α := α) self, forward_in_pipeline := Gen.projections.conversions.PushPop.forward_in_pipeline (α := α) self, inverse_in_pipeline := Gen.projections.conversions.PushPop.inverse_in_pipeline (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.conversions.Set.toStep {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.conversions.Set.forward (α := α) self, inverse := Gen.projections.conversions.Set.inverse (α := α) self, input_kind := Gen.projections.conversions.Set.input_kind (α := α) self, output_kind := Gen.projections.conversions.Set.output_kind (α := α) self, distance_ellipsoid := Gen.projections.conversions.Set.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.conversions.UnitConvert.toStep {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.conversions.UnitConvert.forward (α := α) self, inverse := Gen.projections.conversions.UnitConvert.inverse (α := α) self, input_kind := Gen.projections.conversions.UnitConvert.input_kind (α := α) self, output_kind := Gen.projections.conversions.UnitConvert.output_kind (α := α) self, distance_ellipsoid := Gen.projections.conversions.UnitConvert.distance_ellipsoid (α := α) self, affine := Gen.projections.conversions.UnitConvert.affine (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.conversions.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match name with
  | "unitconvert" =>
    let t'2 ← (Gen.projections.conversions.UnitConvert.create (α := α)) params frame
    return some (Gen.projections.conversions.UnitConvert.toStep (α := α) t'2)
  | "noop" =>
    return some (Gen.projections.conversions.Noop.toStep (α := α) Gen.projections.conversions.Noop.mk)
  | "set" =>
    let t'5 ← (Gen.projections.conversions.Set.create (α := α)) params
    return some (Gen.projections.conversions.Set.toStep (α := α) t'5)
  | "push" =>
    let t'7 ← (Gen.projections.conversions.PushPop.create (α := α)) params Gen.projections.conversions.Role.Push
    return some (Gen.projections.conversions.PushPop.toStep (α := α) t'7)
  | "pop" =>
    let t'9 ← (Gen.projections.conversions.PushPop.create (α := α)) params Gen.projections.conversions.Role.Pop
    return some (Gen.projections.conversions.PushPop.toStep (α := α) t'9)
  | _ =>
    return none

end ProjModel
