-- Written by formal/extract from src/projections/stere.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.stere.s00
import ProjModel.Gen.projections.stere.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.stere.Stere.toKernel {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.stere.Stere.forward (α := α) self, inverse := Gen.projections.stere.Stere.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.stere.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.projections.stere.Origin α) := default
  match name with
  | "stere" =>
    let t'3 ← (Gen.projections.stere.origin_stere (α := α)) params frame
    t'1 := t'3
  | "ups" =>
    let t'5 ← (Gen.projections.stere.origin_ups (α := α)) params frame
    t'1 := t'5
  | _ =>
    return none
  let origin := t'1
  let t := Num.abs origin.phi0
  let mode := if (Num.abs (t - (Rs.fracPi2 : α))) < (Gen.projections.stere.EPS10 (α := α) : α) then (if origin.phi0 < (0.0 : α) then Gen.projections.stere.Mode.South else Gen.projections.stere.Mode.North) else (if t > (Gen.projections.stere.EPS10 (α := α) : α) then Gen.projections.stere.Mode.Oblique else Gen.projections.stere.Mode.Equator)
  let ellips := decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α))
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let mut t'7 : (α × α × α × α × α) := default
  if ellips = true then
    match mode with
    | Gen.projections.stere.Mode.North | Gen.projections.stere.Mode.South =>
      let mut t'9 : α := default
      if (Num.abs (origin.phits - (Rs.fracPi2 : α))) < (Gen.projections.stere.EPS10 (α := α) : α) then
        t'9 := ((2.0 : α) * origin.k0) / (Num.sqrt ((Num.powf ((1.0 : α) + e) ((1.0 : α) + e)) * (Num.powf ((1.0 : α) - e) ((1.0 : α) - e))))
      else
        let t'10 := Num.sin origin.phits
        let mut akm1 := (Num.cos origin.phits) / ((Gen.projmath.tsfn (α := α)) origin.phits t'10 e)
        let t'11 := t'10 * e
        akm1 := akm1 / (Num.sqrt ((1.0 : α) - (t'11 * t'11)))
        t'9 := akm1
      let akm1 := t'9
      t'7 := (akm1, (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α))
    | Gen.projections.stere.Mode.Equator | Gen.projections.stere.Mode.Oblique =>
      let t'13 := Num.sin origin.phi0
      let x := ((2.0 : α) * (Num.atan ((Gen.projections.stere.ssfn (α := α)) origin.phi0 t'13 e))) - (Rs.fracPi2 : α)
      let te := t'13 * e
      let akm1 := (((2.0 : α) * origin.k0) * (Num.cos origin.phi0)) / (Num.sqrt ((1.0 : α) - (te * te)))
      t'7 := (akm1, Num.sin x, Num.cos x, (0.0 : α), (0.0 : α))
  else
    match mode with
    | Gen.projections.stere.Mode.Oblique =>
      t'7 := ((2.0 : α) * origin.k0, (0.0 : α), (0.0 : α), Num.sin origin.phi0, Num.cos origin.phi0)
    | Gen.projections.stere.Mode.Equator =>
      t'7 := ((2.0 : α) * origin.k0, (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α))
    | Gen.projections.stere.Mode.South | Gen.projections.stere.Mode.North =>
      let akm1 := if (Num.abs (origin.phits - (Rs.fracPi2 : α))) ≥ (Gen.projections.stere.EPS10 (α := α) : α) then ((Num.cos origin.phits) / (Num.tan ((Rs.fracPi4 : α) - ((0.5 : α) * origin.phits)))) else ((2.0 : α) * origin.k0)
      t'7 := (akm1, (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α))
  let (akm1, sin_x1, cos_x1, sinph0, cosph0) := t'7
  let placed := if name = "ups" then ({ frame with lam0 := (0.0 : α), x0 := (2000000.0 : α), y0 := (2000000.0 : α) } : (Gen.engine.Frame α)) else frame
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.stere.Stere.toKernel (α := α) ({ mode := mode, sin_x1 := sin_x1, cos_x1 := cos_x1, akm1 := akm1, sinph0 := sinph0, cosph0 := cosph0, phi0 := origin.phi0, e := e, ellips := ellips } : (Gen.projections.stere.Stere α))))

end ProjModel
