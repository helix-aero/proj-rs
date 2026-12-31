-- Written by formal/extract from src/projections/krovak.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.krovak.s00
import ProjModel.Gen.projections.krovak.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.krovak.Krovak.toKernel {α : Type} [Num α] (self : (Gen.projections.krovak.Krovak α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.krovak.Krovak.forward (α := α) self, inverse := Gen.projections.krovak.Krovak.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.krovak.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : Bool := default
  match name with
  | "krovak" =>
    t'1 := false
  | "mod_krovak" =>
    t'1 := true
  | _ =>
    return none
  let modified := t'1
  let e := Num.sqrt (Gen.projections.krovak.BESSEL_ES (α := α) : α)
  let phi0 := if (Gen.engine.Params.flag (α := α) params "lat_0") = true then frame.phi0 else (Gen.projections.krovak.DEFAULT_PHI0 (α := α) : α)
  let lam0 := if (Gen.engine.Params.flag (α := α) params "lon_0") = true then frame.lam0 else (Gen.projections.krovak.DEFAULT_LAM0 (α := α) : α)
  let k0 := if ((Gen.engine.Params.flag (α := α) params "k") = true) ∨ ((Gen.engine.Params.flag (α := α) params "k_0") = true) then frame.k0 else (0.9999 : α)
  let alpha := Num.sqrt ((1.0 : α) + (((Gen.projections.krovak.BESSEL_ES (α := α) : α) * (Num.powi (Num.cos phi0) (4 : Int))) / ((1.0 : α) - (Gen.projections.krovak.BESSEL_ES (α := α) : α))))
  let u0 := Num.asin ((Num.sin phi0) / alpha)
  let g := Num.powf (((1.0 : α) + (e * (Num.sin phi0))) / ((1.0 : α) - (e * (Num.sin phi0)))) ((alpha * e) / (2.0 : α))
  let tan_half := Num.tan ((phi0 / (2.0 : α)) + (Rs.fracPi4 : α))
  if Num.eq tan_half (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_0: lat_0 + PI/4 should be different from 0")
  let k := ((Num.tan ((u0 / (2.0 : α)) + (Rs.fracPi4 : α))) / (Num.powf tan_half alpha)) * g
  let n0 := (Num.sqrt ((1.0 : α) - (Gen.projections.krovak.BESSEL_ES (α := α) : α))) / ((1.0 : α) - ((Gen.projections.krovak.BESSEL_ES (α := α) : α) * (Num.powi (Num.sin phi0) (2 : Int))))
  let sqrt_one_minus_es := Num.sqrt ((1.0 : α) - (Gen.projections.krovak.BESSEL_ES (α := α) : α))
  let third := ((1.0 : α) - sqrt_one_minus_es) / ((1.0 : α) + sqrt_one_minus_es)
  let cgb : (Array α) := ((Gen.projmath.auxlat_coeffs (α := α)) third Gen.projmath.AuxLat.Conformal Gen.projmath.AuxLat.Geographic).getD default
  let ad := (Rs.fracPi2 : α) - (Gen.projections.krovak.UQ (α := α) : α)
  let n := Num.sin (Gen.projections.krovak.S0 (α := α) : α)
  let tan_s0 := Num.tan (((Gen.projections.krovak.S0 (α := α) : α) / (2.0 : α)) + (Rs.fracPi4 : α))
  let rho0 := (k0 * n0) / (Num.tan (Gen.projections.krovak.S0 (α := α) : α))
  let bessel : (Gen.ellipsoid.Ellipsoid α) := ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) (Gen.projections.krovak.BESSEL_A (α := α) : α) (Gen.projections.krovak.BESSEL_ES (α := α) : α)).toOption.getD default
  let placed := ({ frame with lam0 := lam0, earth := bessel, factor_es := Gen.ellipsoid.Ellipsoid.es' (α := α) bessel, factor_one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) bessel } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.krovak.Krovak.toKernel (α := α) ({ alpha := alpha, k := k, n := n, rho0 := rho0, easting_northing := !(Gen.engine.Params.flag (α := α) params "czech"), modified := modified, e := e, x0 := frame.x0, y0 := frame.y0, sin_ad := Num.sin ad, cos_ad := Num.cos ad, sin_s0 := n, tan_s0 := tan_s0, rho_num := rho0 * (Num.powf tan_s0 n), inv_alpha := (1.0 : α) / alpha, inv_n := (1.0 : α) / n, k_pow := Num.powf k ((-1.0 : α) / alpha), cgb := cgb } : (Gen.projections.krovak.Krovak α))))

end ProjModel
