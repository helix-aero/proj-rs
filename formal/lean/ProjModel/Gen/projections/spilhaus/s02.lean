-- Written by formal/extract from src/projections/spilhaus.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.generic_inverse.s01
import ProjModel.Gen.projections.spilhaus.s00
import ProjModel.Gen.projections.spilhaus.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.spilhaus.adams_ws2_inverse {α : Type} [Num α] (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := (Rs.clampF (y / (2.62181347 : α)) (-1.0 : α) (1.0 : α)) * (Rs.fracPi2 : α); let lam := if (Num.abs phi) ≥ (Rs.fracPi2 : α) then (0.0 : α) else ((Rs.clampF ((x / (2.62205760 : α)) / (Num.cos phi)) (-1.0 : α) (1.0 : α)) * (Num.pi : α)); (Gen.projections.generic_inverse.generic_inverse_2d (α := α)) x y lam phi (Gen.projections.spilhaus.ADAMS_INV_TOL (α := α) : α) (Gen.projections.spilhaus.adams_ws2_forward (α := α)))

@[nospecialize] def Gen.projections.spilhaus.Spilhaus.inverse {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let factor := (1.0 : α) / (self.conformal_distortion * self.k0)
  let xa := (-((x * self.cosrot) + (y * (-self.sinrot)))) * factor
  let ya := (-((x * self.sinrot) + (y * self.cosrot))) * factor
  let t'1 ← (Gen.projections.spilhaus.adams_ws2_inverse (α := α)) xa ya
  let (lam_s, phi_s) := t'1
  let cosphi_s := Num.cos phi_s
  let sinphi_s := Num.sin phi_s
  let coslam_s := Num.cos (lam_s - self.beta)
  let sinlam_s := Num.sin (lam_s - self.beta)
  let t'2 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) ((self.sinalpha * sinphi_s) + ((self.cosalpha * cosphi_s) * coslam_s))) : (Except Gen.engine.TransformError α))
  let phi_c := t'2
  let lam := self.lambda_0 + ((Gen.projmath.aatan2 (α := α)) (cosphi_s * sinlam_s) (((self.sinalpha * cosphi_s) * coslam_s) - (self.cosalpha * sinphi_s)))
  let t'3 ← (Gen.projections.spilhaus.conformal_lat_inverse (α := α)) phi_c self.e
  let phi := t'3
  return (lam, phi)

@[nospecialize] def Gen.projections.spilhaus.Spilhaus.toKernel {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.spilhaus.Spilhaus.forward (α := α) self, inverse := Gen.projections.spilhaus.Spilhaus.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.spilhaus.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "spilhaus" then
    return none
  let phi0 := if (Gen.engine.Params.flag (α := α) params "lat_0") = true then frame.phi0 else (Rs.toRadians (Gen.projections.spilhaus.DEFAULT_LAT0_DEG (α := α) : α))
  let t'1 ← Gen.engine.Params.radians (α := α) params "azi"
  let azimuth := t'1.getD (Rs.toRadians (Gen.projections.spilhaus.DEFAULT_AZI_DEG (α := α) : α))
  let t'2 ← Gen.engine.Params.radians (α := α) params "rot"
  let rotation := t'2.getD (Rs.toRadians (Gen.projections.spilhaus.DEFAULT_ROT_DEG (α := α) : α))
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let chi0 := (Gen.projections.spilhaus.conformal_lat (α := α)) phi0 e
  let sinalpha := (-(Num.cos chi0)) * (Num.cos azimuth)
  let cosalpha := Num.sqrt ((1.0 : α) - (sinalpha * sinalpha))
  let lambda_0 := Num.atan2 (Num.tan azimuth) (-(Num.sin chi0))
  let beta := (Num.pi : α) + (Num.atan2 (-(Num.sin azimuth)) (-(Num.tan chi0)))
  let conformal_distortion := ((Gen.projmath.msfn (α := α)) (Num.sin phi0) (Num.cos phi0) (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth)) / (Num.cos chi0)
  let lam0 := if (Gen.engine.Params.flag (α := α) params "lon_0") = true then frame.lam0 else (Rs.toRadians (Gen.projections.spilhaus.DEFAULT_LON0_DEG (α := α) : α))
  let placed := ({ frame with lam0 := lam0 } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.spilhaus.Spilhaus.toKernel (α := α) ({ cosalpha := cosalpha, sinalpha := sinalpha, beta := beta, lambda_0 := lambda_0, conformal_distortion := conformal_distortion, cosrot := Num.cos rotation, sinrot := Num.sin rotation, e := e, k0 := frame.k0 } : (Gen.projections.spilhaus.Spilhaus α))))

end ProjModel
