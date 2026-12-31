-- Written by formal/extract from src/projections/labrd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.labrd.s00
import ProjModel.Gen.projections.labrd.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.labrd.Labrd.toKernel {α : Type} [Num α] (self : (Gen.projections.labrd.Labrd α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.labrd.Labrd.forward (α := α) self, inverse := Gen.projections.labrd.Labrd.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.labrd.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "labrd" then
    return none
  if Num.eq frame.phi0 (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_0: lat_0 should be different from 0")
  let t'1 ← Gen.engine.Params.radians (α := α) params "azi"
  let azi := t'1.getD (0.0 : α)
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth
  let sinp := Num.sin frame.phi0
  let t := (1.0 : α) - ((es * sinp) * sinp)
  let n_radius := (1.0 : α) / (Num.sqrt t)
  let radius := (one_es * n_radius) / t
  let k_rg := frame.k0 * (Num.sqrt (n_radius * radius))
  let p0s := Num.atan ((Num.sqrt (radius / n_radius)) * (Num.tan frame.phi0))
  let big_a := sinp / (Num.sin p0s)
  let e_sin := e * sinp
  let c_shift := (((((0.5 : α) * e) * big_a) * (Num.ln (((1.0 : α) + e_sin) / ((1.0 : α) - e_sin)))) - (big_a * (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * frame.phi0)))))) + (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * p0s))))
  let double := azi + azi
  let mut cb := (1.0 : α) / (((12.0 : α) * k_rg) * k_rg)
  let ca := ((1.0 : α) - (Num.cos double)) * cb
  cb := cb * (Num.sin double)
  let cc := (3.0 : α) * ((ca * ca) - (cb * cb))
  let cd := ((6.0 : α) * ca) * cb
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.labrd.Labrd.toKernel (α := α) ({ k_rg := k_rg, p0s := p0s, big_a := big_a, c_shift := c_shift, ca := ca, cb := cb, cc := cc, cd := cd, e := e, k0 := frame.k0, phi0 := frame.phi0, one_es := one_es } : (Gen.projections.labrd.Labrd α))))

end ProjModel
