-- Written by formal/extract from src/projections/framed.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.framed.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.framed.Framed (α : Type) where
  inner : (Gen.engine.Step α)
  frame : (Gen.engine.Frame α)
deriving Inhabited

@[nospecialize] def Gen.engine.framed.Framed.computes_height {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) : Bool :=
  self.inner.computes_height

@[nospecialize] def Gen.engine.framed.Framed.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) : (α × α) :=
  self.inner.distance_ellipsoid

@[nospecialize] def Gen.engine.framed.Framed.enter_forward {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((self.inner.input_kind ≠ Gen.engine.IoKind.Angular) ∨ ((Num.isNan coord.x) = true)) ∨ ((Num.isNan coord.y) = true) then
    return coord
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (x, y) := t'1
  return ({ coord with x := x, y := y } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.framed.Framed.leave_forward {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  (let frame := self.frame; match self.inner.output_kind with | Gen.engine.IoKind.Angular => ({ coord with x := (Gen.engine.wrap_longitude (α := α)) frame.lon_wrap coord.x, z := frame.vfr_meter * (coord.z + frame.z0) } : (Gen.engine.Coord α)) | Gen.engine.IoKind.Cartesian => ({ x := coord.x * frame.fr_meter, y := coord.y * frame.fr_meter, z := coord.z * frame.fr_meter, t := coord.t } : (Gen.engine.Coord α)) | Gen.engine.IoKind.Projected => ({ x := frame.fr_meter * (coord.x + frame.x0), y := frame.fr_meter * (coord.y + frame.y0), z := frame.vfr_meter * (coord.z + frame.z0), t := coord.t } : (Gen.engine.Coord α)) | Gen.engine.IoKind.Degrees | Gen.engine.IoKind.Any => coord)

@[nospecialize] def Gen.engine.framed.Framed.forward {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.engine.framed.Framed.enter_forward (α := α) self coord
  let t'2 ← self.inner.forward t'1
  let coord'3 := t'2
  return Gen.engine.framed.Framed.leave_forward (α := α) self coord'3

@[nospecialize] def Gen.engine.framed.Framed.input_kind {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) : Gen.engine.IoKind :=
  self.inner.input_kind

@[nospecialize] def Gen.engine.framed.Framed.enter_inverse {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  (let frame := self.frame; match self.inner.output_kind with | Gen.engine.IoKind.Angular => ({ coord with z := (frame.vto_meter * coord.z) - frame.z0 } : (Gen.engine.Coord α)) | Gen.engine.IoKind.Cartesian => ({ x := coord.x * frame.to_meter, y := coord.y * frame.to_meter, z := coord.z * frame.to_meter, t := coord.t } : (Gen.engine.Coord α)) | Gen.engine.IoKind.Projected => ({ x := (frame.to_meter * coord.x) - frame.x0, y := (frame.to_meter * coord.y) - frame.y0, z := (frame.vto_meter * coord.z) - frame.z0, t := coord.t } : (Gen.engine.Coord α)) | Gen.engine.IoKind.Degrees | Gen.engine.IoKind.Any => coord)

@[nospecialize] def Gen.engine.framed.Framed.leave_inverse {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) := Id.run do
  if self.inner.input_kind ≠ Gen.engine.IoKind.Angular then
    return coord
  let (x, y) := (Gen.engine.finish_angular (α := α)) self.frame coord.x coord.y
  return ({ coord with x := x, y := y } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.framed.Framed.inverse {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← self.inner.inverse (Gen.engine.framed.Framed.enter_inverse (α := α) self coord)
  let coord'2 := t'1
  return Gen.engine.framed.Framed.leave_inverse (α := α) self coord'2

@[nospecialize] def Gen.engine.framed.Framed.output_kind {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) : Gen.engine.IoKind :=
  self.inner.output_kind

@[nospecialize] def Gen.engine.framed.Framed.output_to_metre {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) : α :=
  self.frame.to_meter

@[nospecialize] def Gen.engine.framed.Framed.toStep {α : Type} [Num α] (self : (Gen.engine.framed.Framed α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.framed.Framed.forward (α := α) self, inverse := Gen.engine.framed.Framed.inverse (α := α) self, input_kind := Gen.engine.framed.Framed.input_kind (α := α) self, output_kind := Gen.engine.framed.Framed.output_kind (α := α) self, distance_ellipsoid := Gen.engine.framed.Framed.distance_ellipsoid (α := α) self, output_to_metre := Gen.engine.framed.Framed.output_to_metre (α := α) self, computes_height := Gen.engine.framed.Framed.computes_height (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.framed.wrap {α : Type} [Num α] (name : String) (inner : (Gen.engine.Step α)) (frame : (Gen.engine.Frame α)) : (Gen.engine.Step α) := Id.run do
  let neutral := ((((((((decide (Num.eq frame.lam0 (0.0 : α))) && (decide (Num.eq frame.from_greenwich (0.0 : α)))) && (decide (Num.eq frame.x0 (0.0 : α)))) && (decide (Num.eq frame.y0 (0.0 : α)))) && (decide (Num.eq frame.z0 (0.0 : α)))) && (decide (Num.eq frame.to_meter (1.0 : α)))) && (decide (Num.eq frame.vto_meter (1.0 : α)))) && (!frame.geoc)) && frame.lon_wrap.isNone
  if (neutral = true) ∨ (¬ (((Gen.engine.framed.BARE (α := α) : (Array String)).contains name) = true)) then
    return inner
  return Gen.engine.framed.Framed.toStep (α := α) ({ inner := inner, frame := frame } : (Gen.engine.framed.Framed α))

end ProjModel
