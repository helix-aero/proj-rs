-- Written by formal/extract from src/projections/interrupted.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.interrupted.SphereTmerc (α : Type) where
  operation : (Gen.engine.Operation α)
  a : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.projections.interrupted.SphereTmerc.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.projections.interrupted.SphereTmerc.forward {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.engine.Operation.forward (α := α) self.operation coord

@[nospecialize] def Gen.projections.interrupted.SphereTmerc.input_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.interrupted.SphereTmerc.inverse {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.engine.Operation.inverse (α := α) self.operation coord

@[nospecialize] def Gen.projections.interrupted.SphereTmerc.output_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

@[nospecialize] def Gen.projections.interrupted.SphereTmerc.toStep {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.interrupted.SphereTmerc.forward (α := α) self, inverse := Gen.projections.interrupted.SphereTmerc.inverse (α := α) self, input_kind := Gen.projections.interrupted.SphereTmerc.input_kind (α := α) self, output_kind := Gen.projections.interrupted.SphereTmerc.output_kind (α := α) self, distance_ellipsoid := Gen.projections.interrupted.SphereTmerc.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

end ProjModel
