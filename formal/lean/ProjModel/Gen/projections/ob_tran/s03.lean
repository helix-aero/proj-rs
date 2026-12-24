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

structure Gen.projections.ob_tran.ObTran (α : Type) where
  frame : (Gen.engine.Frame α)
  lamp : α
  sin_pole : α
  cos_pole : α
  transverse : Bool
  child : (Option (Gen.engine.Operation α))
  has_inverse : Bool
deriving Inhabited

def Gen.projections.ob_tran.ObTran.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Gen.projections.ob_tran.ObTran.rotate_transverse {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (lam : α) (phi : α) (inverse : Bool) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.ob_tran.ObTran.rotate {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (lam : α) (phi : α) (inverse : Bool) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.ob_tran.ObTran.forward {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← (Gen.projections.ob_tran.geographic (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let t'2 ← Gen.projections.ob_tran.ObTran.rotate (α := α) self lam phi false
  let (lam'3, phi'4) := t'2
  match self.child with
  | some child =>
    return (← Gen.engine.Operation.forward (α := α) child ({ x := lam'3, y := phi'4, z := coord.z, t := coord.t } : (Gen.engine.Coord α)))
  | _ =>
    pure ()
  return ({ x := lam'3, y := phi'4, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.ob_tran.ObTran.input_kind {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.ob_tran.ObTran.inverse {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ (self.has_inverse = true) then
    throw Gen.engine.TransformError.NoInverse
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let mut t'1 : (α × α) := default
  match self.child with
  | some child =>
    let t'3 ← Gen.engine.Operation.inverse (α := α) child coord
    let geo := t'3
    let t'4 ← Gen.projections.ob_tran.ObTran.rotate (α := α) self geo.x geo.y true
    t'1 := t'4
  | _ =>
    let t'6 ← Gen.projections.ob_tran.ObTran.rotate (α := α) self coord.x coord.y true
    t'1 := t'6
  let (lam, phi) := t'1
  let mut lam'7 := (lam + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam'7 := (Gen.angle.adjlon (α := α)) lam'7
  return ({ x := lam'7, y := phi, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.ob_tran.ObTran.output_kind {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

def Gen.projections.ob_tran.ObTran.toStep {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.ob_tran.ObTran.forward (α := α) self, inverse := Gen.projections.ob_tran.ObTran.inverse (α := α) self, input_kind := Gen.projections.ob_tran.ObTran.input_kind (α := α) self, output_kind := Gen.projections.ob_tran.ObTran.output_kind (α := α) self, distance_ellipsoid := Gen.projections.ob_tran.ObTran.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

end ProjModel
