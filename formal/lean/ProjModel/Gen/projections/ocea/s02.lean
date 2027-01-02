-- Written by formal/extract from src/projections/ocea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.ocea.s00
import ProjModel.Gen.projections.ocea.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ocea.Ocea.toKernel {α : Type} [Num α] (self : (Gen.projections.ocea.Ocea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ocea.Ocea.forward (α := α) self, inverse := Gen.projections.ocea.Ocea.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.ocea.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "ocea" then
    return none
  let mut t'1 : (α × α) := default
  if (Gen.engine.Params.flag (α := α) params "alpha") = true then
    let t'2 ← Gen.engine.Params.radians (α := α) params "alpha"
    let alpha := (Num.pi : α) + (t'2.getD (0.0 : α))
    let t'3 ← Gen.engine.Params.radians (α := α) params "lonc"
    let lonz := t'3.getD (0.0 : α)
    let lam_p := (Num.atan2 (-(Num.cos alpha)) ((-(Num.sin frame.phi0)) * (Num.sin alpha))) + lonz
    let phi_p := Num.asin ((Num.cos frame.phi0) * (Num.sin alpha))
    t'1 := (lam_p, phi_p)
  else
    let t'4 ← Gen.engine.Params.radians (α := α) params "lat_1"
    let phi1 := t'4.getD (0.0 : α)
    let t'5 ← Gen.engine.Params.radians (α := α) params "lat_2"
    let phi2 := t'5.getD (0.0 : α)
    let t'6 ← Gen.engine.Params.radians (α := α) params "lon_1"
    let lam1 := t'6.getD (0.0 : α)
    let t'7 ← Gen.engine.Params.radians (α := α) params "lon_2"
    let lam2 := t'7.getD (0.0 : α)
    let y := (((Num.cos phi1) * (Num.sin phi2)) * (Num.cos lam1)) - (((Num.sin phi1) * (Num.cos phi2)) * (Num.cos lam2))
    let x := (((Num.sin phi1) * (Num.cos phi2)) * (Num.sin lam2)) - (((Num.cos phi1) * (Num.sin phi2)) * (Num.sin lam1))
    let mut lam_p := Num.atan2 y x
    if Num.eq lam1 (-(Rs.fracPi2 : α)) then
      lam_p := -lam_p
    let cos_diff := Num.cos (lam_p - lam1)
    let tan_phi1 := Num.tan phi1
    let phi_p := if Num.eq tan_phi1 (0.0 : α) then (if cos_diff ≥ (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)) else (Num.atan ((-cos_diff) / tan_phi1))
    t'1 := (lam_p, phi_p)
  let (lam_p, phi_p) := t'1
  let lam0 := lam_p + (Rs.fracPi2 : α)
  let placed := ({ frame with lam0 := lam0 } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.ocea.Ocea.toKernel (α := α) ({ rok := (1.0 : α) / frame.k0, rtk := frame.k0, sinphi := Num.sin phi_p, cosphi := Num.cos phi_p } : (Gen.projections.ocea.Ocea α))))

end ProjModel
