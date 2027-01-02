-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.gridshift.Deferred (α : Type) where
  placeholder : (Gen.engine.Step α)
  params : Gen.engine.Params
  frame : (Gen.engine.Frame α)
  grids : String
  make : (Gen.engine.Params → (Gen.engine.Frame α) → String → (Except Gen.engine.CreateError (Gen.engine.Step α)))
  network : (Gen.network.GridContext α)
  loaded : (Option (Gen.engine.Step α))
  once : Bool
  failed : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.Deferred.computes_height {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) : Bool :=
  self.placeholder.computes_height

@[nospecialize] def Gen.projections.gridshift.Deferred.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) : (α × α) :=
  self.placeholder.distance_ellipsoid

@[nospecialize] def Gen.projections.gridshift.Deferred.only_probed {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) : Bool :=
  self.loaded.isNone && (Gen.network.inverse_probe_only (α := α))

@[nospecialize] def Gen.projections.gridshift.Deferred.resolve {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) : (Except Gen.engine.TransformError (Gen.engine.Step α)) := do
  match self.loaded with
  | some step =>
    return step
  | _ =>
    pure ()
  if (self.once = true) ∧ (self.failed = true) then
    throw Gen.engine.TransformError.NetworkUnavailable
  let t'3 ← (Except.mapError (fun (_ : Gen.engine.CreateError) => (Id.run do
          return Gen.engine.TransformError.NetworkUnavailable)) ((Gen.network.with_context (α := α)) self.network (fun (_ : Unit) => ((Gen.projections.gridshift.with_files_kept_open (α := α)) (fun (_ : Unit) => self.make self.params self.frame self.grids) : (Except Gen.engine.CreateError (Gen.engine.Step α)))) : (Except Gen.engine.CreateError (Gen.engine.Step α))))
  let step := t'3
  return self.loaded.getD ((fun (_ : Unit) => step) ())

@[nospecialize] def Gen.projections.gridshift.Deferred.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if (Gen.projections.gridshift.Deferred.only_probed (α := α) self) = true then
    return (← self.placeholder.forward coord)
  let t'1 ← Gen.projections.gridshift.Deferred.resolve (α := α) self
  t'1.forward coord

@[nospecialize] def Gen.projections.gridshift.Deferred.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) : Gen.engine.IoKind :=
  self.placeholder.input_kind

@[nospecialize] def Gen.projections.gridshift.Deferred.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if (Gen.projections.gridshift.Deferred.only_probed (α := α) self) = true then
    return (← self.placeholder.inverse coord)
  let t'1 ← Gen.projections.gridshift.Deferred.resolve (α := α) self
  t'1.inverse coord

@[nospecialize] def Gen.projections.gridshift.Deferred.needs_pipeline_stack {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) : Bool :=
  self.placeholder.needs_pipeline_stack

@[nospecialize] def Gen.projections.gridshift.Deferred.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) : Gen.engine.IoKind :=
  self.placeholder.output_kind

@[nospecialize] def Gen.projections.gridshift.Deferred.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.Deferred α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.Deferred.forward (α := α) self, inverse := Gen.projections.gridshift.Deferred.inverse (α := α) self, input_kind := Gen.projections.gridshift.Deferred.input_kind (α := α) self, output_kind := Gen.projections.gridshift.Deferred.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.Deferred.distance_ellipsoid (α := α) self, computes_height := Gen.projections.gridshift.Deferred.computes_height (α := α) self, needs_pipeline_stack := Gen.projections.gridshift.Deferred.needs_pipeline_stack (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

end ProjModel
