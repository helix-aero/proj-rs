-- Written by formal/extract from src/projections/tpeqd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.tpeqd.s00
import ProjModel.Gen.projections.tpeqd.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.tpeqd.Tpeqd.toKernel {α : Type} [Num α] (self : (Gen.projections.tpeqd.Tpeqd α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.tpeqd.Tpeqd.forward (α := α) self, inverse := Gen.projections.tpeqd.Tpeqd.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.tpeqd.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "tpeqd" then
    return none
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let phi1 := t'1.getD (0.0 : α)
  let t'2 ← Gen.engine.Params.radians (α := α) params "lon_1"
  let lam1 := t'2.getD (0.0 : α)
  let t'3 ← Gen.engine.Params.radians (α := α) params "lat_2"
  let phi2 := t'3.getD (0.0 : α)
  let t'4 ← Gen.engine.Params.radians (α := α) params "lon_2"
  let lam2 := t'4.getD (0.0 : α)
  if (Num.eq phi1 phi2) ∧ (Num.eq lam1 lam2) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let mut dlam2 := (Gen.angle.adjlon (α := α)) (lam2 - lam1)
  let lam0 := (Gen.angle.adjlon (α := α)) (lam1 + ((0.5 : α) * dlam2))
  let cp1 := Num.cos phi1
  let cp2 := Num.cos phi2
  let sp1 := Num.sin phi1
  let sp2 := Num.sin phi2
  let cs := cp1 * sp2
  let sc := sp1 * cp2
  let ccs := (cp1 * cp2) * (Num.sin dlam2)
  let along := cs - (sc * (Num.cos dlam2))
  let z02 := Num.atan2 (Num.hypot (cp2 * (Num.sin dlam2)) along) ((sp1 * sp2) + ((cp1 * cp2) * (Num.cos dlam2)))
  if (Num.eq z02 (0.0 : α)) ∨ ((Num.eq (Num.abs phi1) (Rs.fracPi2 : α)) ∧ (Num.eq (Num.abs phi2) (Rs.fracPi2 : α))) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let hz0 := (0.5 : α) * z02
  let a12 := Num.atan2 (cp2 * (Num.sin dlam2)) along
  let t'5 ← Except.mapError (fun (() : Unit) => Gen.engine.CreateError.IllegalValue "lat_1") ((Gen.projmath.aasin (α := α)) (cp1 * (Num.sin a12)))
  let pp := t'5
  let lp := (Gen.angle.adjlon (α := α)) ((Num.atan2 (cp1 * (Num.cos a12)) sp1) - hz0)
  dlam2 := dlam2 * (0.5 : α)
  let lamc := ((Rs.fracPi2 : α) - (Num.atan2 ((Num.sin a12) * sp1) (Num.cos a12))) - dlam2
  let placed := ({ frame with lam0 := lam0 } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.tpeqd.Tpeqd.toKernel (α := α) ({ cp1 := cp1, sp1 := sp1, cp2 := cp2, sp2 := sp2, ccs := ccs, cs := cs, sc := sc, r2z0 := (0.5 : α) / z02, z02 := z02 * z02, dlam2 := dlam2, hz0 := hz0, thz0 := Num.tan hz0, rhshz0 := (0.5 : α) / (Num.sin hz0), ca := Num.cos pp, sa := Num.sin pp, lp := lp, lamc := lamc } : (Gen.projections.tpeqd.Tpeqd α))))

end ProjModel
