-- Written by formal/extract from src/projections/spilhaus.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projections.generic_inverse
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.spilhaus.KEYS {α : Type} [Num α] : (Array String) :=
  #["azi", "rot"]

def Gen.projections.spilhaus.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "spilhaus" then (some (Gen.projections.spilhaus.KEYS (α := α) : (Array String))) else none

def Gen.projections.spilhaus.ADAMS_INV_TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.spilhaus.DEFAULT_AZI_DEG {α : Type} [Num α] : α :=
  (40.17823482 : α)

def Gen.projections.spilhaus.DEFAULT_LAT0_DEG {α : Type} [Num α] : α :=
  (-49.56371678 : α)

def Gen.projections.spilhaus.DEFAULT_LON0_DEG {α : Type} [Num α] : α :=
  (66.94970198 : α)

def Gen.projections.spilhaus.DEFAULT_ROT_DEG {α : Type} [Num α] : α :=
  (45.0 : α)

def Gen.projections.spilhaus.ELL_C {α : Type} [Num α] : (Array α) :=
  #[(-8.58691003636495e-07 : α), (2.02692115653689e-07 : α), (3.12960480765314e-05 : α), (5.30394739921063e-05 : α), (-0.0012804644680613 : α), (-0.00575574836830288 : α), (0.0914203033408211 : α)]

def Gen.projections.spilhaus.ELL_C0 {α : Type} [Num α] : α :=
  (2.19174570831038 : α)

def Gen.projections.spilhaus.RSQRT2 {α : Type} [Num α] : α :=
  (0.7071067811865476 : α)

structure Gen.projections.spilhaus.Spilhaus (α : Type) where
  cosalpha : α
  sinalpha : α
  beta : α
  lambda_0 : α
  conformal_distortion : α
  cosrot : α
  sinrot : α
  e : α
  k0 : α
  default_lam0 : (Option α)
  over : Bool
deriving Inhabited

def Gen.projections.spilhaus.Spilhaus.reduced_lon {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) (lam : α) : α := Id.run do
  let .some lam0 := self.default_lam0
    | return lam
  let shifted := lam - lam0
  if self.over = true then
    return shifted
  else
    return (Gen.angle.adjlon (α := α)) shifted

def Gen.projections.spilhaus.domain_err {α : Type} [Num α] {T' : Type} [Inhabited T'] (result : (Except Unit T')) : (Except Gen.engine.TransformError T') :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) result

def Gen.projections.spilhaus.ell_int_5 {α : Type} [Num α] (phi : α) : α := Id.run do
  let mut y := phi * (Rs.frac2Pi : α)
  y := (((2.0 : α) * y) * y) - (1.0 : α)
  let y2 := (2.0 : α) * y
  let mut d1 := (0.0 : α)
  let mut d2 := (0.0 : α)
  for coeff in (Gen.projections.spilhaus.ELL_C (α := α) : (Array α)) do
    let temp := d1
    d1 := ((y2 * d1) - d2) + coeff
    d2 := temp
  return phi * (((y * d1) - d2) + ((0.5 : α) * (Gen.projections.spilhaus.ELL_C0 (α := α) : α)))

def Gen.projections.spilhaus.adams_ws2_forward {α : Type} [Num α] (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let spp := Num.tan ((0.5 : α) * phi)
  let t'1 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) spp) : (Except Gen.engine.TransformError α))
  let a_lin := (Num.cos t'1) * (Num.sin ((0.5 : α) * lam))
  let sm := decide ((spp + a_lin) < (0.0 : α))
  let sn := decide ((spp - a_lin) < (0.0 : α))
  let t'2 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aacos (α := α)) spp) : (Except Gen.engine.TransformError α))
  let b := t'2
  let t'3 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aacos (α := α)) a_lin) : (Except Gen.engine.TransformError α))
  let a := t'3
  let t'4 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) (Num.sqrt ((1.0 : α) + (Num.min (Num.cos (a + b)) (0.0 : α))))) : (Except Gen.engine.TransformError α))
  let mut m := t'4
  if sm = true then
    m := -m
  let t'5 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) (Num.sqrt (Num.abs ((1.0 : α) - (Num.max (Num.cos (a - b)) (0.0 : α)))))) : (Except Gen.engine.TransformError α))
  let mut n := t'5
  if sn = true then
    n := -n
  let x := (Gen.projections.spilhaus.ell_int_5 (α := α)) m
  let y := (Gen.projections.spilhaus.ell_int_5 (α := α)) n
  return ((Gen.projections.spilhaus.RSQRT2 (α := α) : α) * (x - y), (Gen.projections.spilhaus.RSQRT2 (α := α) : α) * (x + y))

def Gen.projections.spilhaus.conformal_lat {α : Type} [Num α] (phi : α) (e : α) : α := Id.run do
  if Num.eq e (0.0 : α) then
    return phi
  let sphi := Num.sin phi
  let cphi := Num.cos phi
  return Num.atan (Num.sinh ((Num.asinh (sphi / cphi)) - (e * (Num.atanh (e * sphi)))))

def Gen.projections.spilhaus.Spilhaus.forward {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lam'1 := Gen.projections.spilhaus.Spilhaus.reduced_lon (α := α) self lam
  let phi_c := (Gen.projections.spilhaus.conformal_lat (α := α)) phi self.e
  let cosphi_c := Num.cos phi_c
  let sinphi_c := Num.sin phi_c
  let coslam := Num.cos (lam'1 - self.lambda_0)
  let sinlam := Num.sin (lam'1 - self.lambda_0)
  let t'2 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) ((self.sinalpha * sinphi_c) - ((self.cosalpha * cosphi_c) * coslam))) : (Except Gen.engine.TransformError α))
  let phi_a := t'2
  let mut lam_a := self.beta + (Num.atan2 (cosphi_c * sinlam) (((self.sinalpha * cosphi_c) * coslam) + (self.cosalpha * sinphi_c)))
  for _ in [0:Rs.loopFuel] do
    if ¬ (lam_a > (Num.pi : α)) then break
    lam_a := lam_a - ((Num.pi : α) * (2.0 : α))
  for _ in [0:Rs.loopFuel] do
    if ¬ (lam_a < (-(Num.pi : α))) then break
    lam_a := lam_a + ((Num.pi : α) * (2.0 : α))
  let t'3 ← (Gen.projections.spilhaus.adams_ws2_forward (α := α)) lam_a phi_a
  let (xa, ya) := t'3
  let factor := self.conformal_distortion * self.k0
  let x := (-((xa * self.cosrot) + (ya * self.sinrot))) * factor
  let y := (-((xa * (-self.sinrot)) + (ya * self.cosrot))) * factor
  return (x, y)

def Gen.projections.spilhaus.Spilhaus.restore_lon {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) (lam : α) : α :=
  match self.default_lam0 with | .some lam0 => lam + lam0 | .none => lam

def Gen.projections.spilhaus.adams_ws2_inverse {α : Type} [Num α] (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := (Rs.clampF (y / (2.62181347 : α)) (-1.0 : α) (1.0 : α)) * (Rs.fracPi2 : α); let lam := if (Num.abs phi) ≥ (Rs.fracPi2 : α) then (0.0 : α) else ((Rs.clampF ((x / (2.62205760 : α)) / (Num.cos phi)) (-1.0 : α) (1.0 : α)) * (Num.pi : α)); (Gen.projections.generic_inverse.generic_inverse_2d (α := α)) x y lam phi (Gen.projections.spilhaus.ADAMS_INV_TOL (α := α) : α) (Gen.projections.spilhaus.adams_ws2_forward (α := α)))

def Gen.projections.spilhaus.conformal_lat_inverse {α : Type} [Num α] (chi : α) (e : α) : (Except Gen.engine.TransformError α) := do
  if Num.eq e (0.0 : α) then
    return chi
  let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.sinhpsi2tanphi (α := α)) (Num.tan chi) e)
  let tau := t'1
  return Num.atan tau

def Gen.projections.spilhaus.Spilhaus.inverse {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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
  return (Gen.projections.spilhaus.Spilhaus.restore_lon (α := α) self lam, phi)

def Gen.projections.spilhaus.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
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
  let default_lam0 := if (Gen.engine.Params.flag (α := α) params "lon_0") = true then none else (some (Rs.toRadians (Gen.projections.spilhaus.DEFAULT_LON0_DEG (α := α) : α)))
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.spilhaus.Spilhaus.forward (α := α) ({ cosalpha := cosalpha, sinalpha := sinalpha, beta := beta, lambda_0 := lambda_0, conformal_distortion := conformal_distortion, cosrot := Num.cos rotation, sinrot := Num.sin rotation, e := e, k0 := frame.k0, default_lam0 := default_lam0, over := frame.over } : (Gen.projections.spilhaus.Spilhaus α))) (Gen.projections.spilhaus.Spilhaus.inverse (α := α) ({ cosalpha := cosalpha, sinalpha := sinalpha, beta := beta, lambda_0 := lambda_0, conformal_distortion := conformal_distortion, cosrot := Num.cos rotation, sinrot := Num.sin rotation, e := e, k0 := frame.k0, default_lam0 := default_lam0, over := frame.over } : (Gen.projections.spilhaus.Spilhaus α))))

end ProjModel
