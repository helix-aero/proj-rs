-- Written by formal/extract from src/projections/webmerc_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.gpu.program
import ProjModel.Gen.merc.s00
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.webmerc_batch.WebMercStep (α : Type) where
  scalar : (Gen.engine.Step α)
  frame : (Gen.engine.Frame α)
  merc : (Gen.merc.Mercator α)
deriving Inhabited

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.angular_input_forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.angular_input_forward

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.angular_output_forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.angular_output_forward

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.computes_height {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.computes_height

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.degree_input_forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.degree_input_forward

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.degree_output_forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.degree_output_forward

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : (α × α) :=
  self.scalar.distance_ellipsoid

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  self.scalar.forward coord

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.forward_in_pipeline {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let t'3 := self.scalar.forward_in_pipeline coord stack
  match t'3 with
  | .ok (t'1, t'2) =>
    stack := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, stack)

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.input_kind {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Gen.engine.IoKind :=
  self.scalar.input_kind

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.inverse {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  self.scalar.inverse coord

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.inverse_in_pipeline {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let t'3 := self.scalar.inverse_in_pipeline coord stack
  match t'3 with
  | .ok (t'1, t'2) =>
    stack := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, stack)

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.lower_gpu {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (way : Gen.proj.Direction) (program : (Gen.gpu.program.GpuProgram α)) : (Bool × (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program := program
  let (t'1, t'2) := self.scalar.lower_gpu way program
  program := t'2
  return (t'1, program)

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.needs_pipeline_stack {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.needs_pipeline_stack

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.output_kind {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Gen.engine.IoKind :=
  self.scalar.output_kind

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.output_to_metre {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : α :=
  self.scalar.output_to_metre

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.unit_projection {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : (Option (Gen.engine.UnitProjection α)) :=
  self.scalar.unit_projection

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.toStep {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.webmerc_batch.WebMercStep.forward (α := α) self, inverse := Gen.projections.webmerc_batch.WebMercStep.inverse (α := α) self, angular_input_forward := Gen.projections.webmerc_batch.WebMercStep.angular_input_forward (α := α) self, angular_output_forward := Gen.projections.webmerc_batch.WebMercStep.angular_output_forward (α := α) self, degree_input_forward := Gen.projections.webmerc_batch.WebMercStep.degree_input_forward (α := α) self, degree_output_forward := Gen.projections.webmerc_batch.WebMercStep.degree_output_forward (α := α) self, input_kind := Gen.projections.webmerc_batch.WebMercStep.input_kind (α := α) self, output_kind := Gen.projections.webmerc_batch.WebMercStep.output_kind (α := α) self, distance_ellipsoid := Gen.projections.webmerc_batch.WebMercStep.distance_ellipsoid (α := α) self, output_to_metre := Gen.projections.webmerc_batch.WebMercStep.output_to_metre (α := α) self, unit_projection := Gen.projections.webmerc_batch.WebMercStep.unit_projection (α := α) self, computes_height := Gen.projections.webmerc_batch.WebMercStep.computes_height (α := α) self, needs_pipeline_stack := Gen.projections.webmerc_batch.WebMercStep.needs_pipeline_stack (α := α) self, lower_gpu := Gen.projections.webmerc_batch.WebMercStep.lower_gpu (α := α) self, forward_in_pipeline := Gen.projections.webmerc_batch.WebMercStep.forward_in_pipeline (α := α) self, inverse_in_pipeline := Gen.projections.webmerc_batch.WebMercStep.inverse_in_pipeline (α := α) self }
  { base with pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.webmerc_batch.wrap {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (scalar : (Gen.engine.Step α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if frame.over = true then
    return scalar
  let t'1 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.merc.Mercator.try_sphere (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) (0.0 : α) (1.0 : α) (0.0 : α) (0.0 : α))
  let merc := t'1
  return Gen.projections.webmerc_batch.WebMercStep.toStep (α := α) ({ scalar := scalar, frame := frame, merc := merc } : (Gen.projections.webmerc_batch.WebMercStep α))

end ProjModel
