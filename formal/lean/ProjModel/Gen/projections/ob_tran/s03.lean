-- Written by formal/extract from src/projections/ob_tran.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s02
import ProjModel.Gen.projections.ob_tran.s00
import ProjModel.Gen.projections.ob_tran.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.ob_tran.Target (α : Type) where
  | Angles
  | Geocent
  | Projection (f0 : (Gen.engine.Operation α))
deriving Inhabited

structure Gen.projections.ob_tran.ObTran (α : Type) where
  frame : (Gen.engine.Frame α)
  lamp : α
  sin_pole : α
  cos_pole : α
  transverse : Bool
  target : (Gen.projections.ob_tran.Target α)
deriving Inhabited

@[nospecialize] def Gen.projections.ob_tran.ObTran.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.projections.ob_tran.ObTran.rotate_transverse {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (lam : α) (phi : α) (inverse : Bool) : (Except Gen.engine.TransformError (α × α)) := do
  if inverse = true then
    let cosphi := Num.cos phi
    let shifted := lam - self.lamp
    let lam'1 := (Gen.projections.ob_tran.atan2_small (α := α)) (cosphi * (Num.sin shifted)) (-(Num.sin phi))
    let t'2 ← (Gen.projections.ob_tran.asin_checked (α := α)) (cosphi * (Num.cos shifted))
    let phi'3 := t'2
    return (lam'1, phi'3)
  else
    let cosphi := Num.cos phi
    let coslam := Num.cos lam
    let lam'4 := (Gen.angle.adjlon (α := α)) (((Gen.projections.ob_tran.atan2_small (α := α)) (cosphi * (Num.sin lam)) (Num.sin phi)) + self.lamp)
    let t'5 ← (Gen.projections.ob_tran.asin_checked (α := α)) ((-cosphi) * coslam)
    let phi'6 := t'5
    return (lam'4, phi'6)

@[nospecialize] def Gen.projections.ob_tran.ObTran.rotate {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (lam : α) (phi : α) (inverse : Bool) : (Except Gen.engine.TransformError (α × α)) := do
  if self.transverse = true then
    return (← Gen.projections.ob_tran.ObTran.rotate_transverse (α := α) self lam phi inverse)
  if inverse = true then
    let shifted := lam - self.lamp
    let (sinphi, cosphi) := (Num.sin phi, Num.cos phi)
    let coslam := Num.cos shifted
    let t'1 ← (Gen.projections.ob_tran.asin_checked (α := α)) ((self.sin_pole * sinphi) + ((self.cos_pole * cosphi) * coslam))
    let phi'2 := t'1
    let lam'3 := (Gen.projections.ob_tran.atan2_small (α := α)) (cosphi * (Num.sin shifted)) (((self.sin_pole * cosphi) * coslam) - (self.cos_pole * sinphi))
    return (lam'3, phi'2)
  else
    let (sinphi, cosphi) := (Num.sin phi, Num.cos phi)
    let coslam := Num.cos lam
    let lam'4 := (Gen.angle.adjlon (α := α)) (((Gen.projections.ob_tran.atan2_small (α := α)) (cosphi * (Num.sin lam)) (((self.sin_pole * cosphi) * coslam) + (self.cos_pole * sinphi))) + self.lamp)
    let t'5 ← (Gen.projections.ob_tran.asin_checked (α := α)) ((self.sin_pole * sinphi) - ((self.cos_pole * cosphi) * coslam))
    let phi'6 := t'5
    return (lam'4, phi'6)

@[nospecialize] def Gen.projections.ob_tran.ObTran.unit {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : (Except Gen.engine.TransformError (Option (Gen.engine.UnitForward α))) :=
  match self.target with | Gen.projections.ob_tran.Target.Angles => .ok none | Gen.projections.ob_tran.Target.Geocent => .ok (some (Gen.projections.ob_tran.Same.toUnitForward (α := α) Gen.projections.ob_tran.Same.mk)) | Gen.projections.ob_tran.Target.Projection child => Rs.okOr (Option.map (fun (unit : (Gen.engine.UnitProjection α)) => some unit.forward) (Gen.engine.Operation.unit_projection (α := α) child)) Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.ob_tran.ObTran.forward {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← (Gen.engine.refuse_infinite (α := α)) coord
  let t'2 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'2
  let t'3 ← Gen.projections.ob_tran.ObTran.rotate (α := α) self lam phi false
  let (lam'4, phi'5) := t'3
  let t'6 ← Gen.projections.ob_tran.ObTran.unit (α := α) self
  let some unit := t'6
    | return ({ coord with x := lam'4, y := phi'5 } : (Gen.engine.Coord α))
  let frame := self.frame
  let t'7 ← unit.unit_forward lam'4 phi'5
  let (x, y) := t'7
  return ({ x := frame.fr_meter * (((Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) * x) + frame.x0), y := frame.fr_meter * (((Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) * y) + frame.y0), z := frame.vfr_meter * (coord.z + frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.ob_tran.ObTran.input_kind {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.ob_tran.ObTran.inverse {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.projections.ob_tran.ObTran.unit (α := α) self
  let unit := t'1
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'2 ← (Gen.engine.refuse_infinite (α := α)) coord
  let frame := self.frame
  let mut t'3 : (α × α × α) := default
  match unit with
  | none =>
    t'3 := (coord.x, coord.y, coord.z)
  | some unit'5 =>
    let x := ((frame.to_meter * coord.x) - frame.x0) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
    let y := ((frame.to_meter * coord.y) - frame.y0) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
    let t'7 ← unit'5.unit_inverse x y
    let (lam, phi) := t'7
    t'3 := (lam, phi, (frame.vto_meter * coord.z) - frame.z0)
  let (lam, phi, z) := t'3
  let t'8 ← Gen.projections.ob_tran.ObTran.rotate (α := α) self lam phi true
  let (lam'9, phi'10) := t'8
  let (x, y) := (Gen.engine.finish_angular (α := α)) frame lam'9 phi'10
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.ob_tran.ObTran.output_kind {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : Gen.engine.IoKind :=
  match self.target with | Gen.projections.ob_tran.Target.Angles => Gen.engine.IoKind.Any | Gen.projections.ob_tran.Target.Geocent | Gen.projections.ob_tran.Target.Projection _ => Gen.engine.IoKind.Projected

@[nospecialize] def Gen.projections.ob_tran.ObTran.toStep {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.ob_tran.ObTran.forward (α := α) self, inverse := Gen.projections.ob_tran.ObTran.inverse (α := α) self, input_kind := Gen.projections.ob_tran.ObTran.input_kind (α := α) self, output_kind := Gen.projections.ob_tran.ObTran.output_kind (α := α) self, distance_ellipsoid := Gen.projections.ob_tran.ObTran.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

end ProjModel
