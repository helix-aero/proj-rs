-- Written by formal/extract from src/projections/spilhaus.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.angle
import ProjModel.Gen.engine
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.spilhaus

def KEYS {α : Type} [Num α] : (Array String) :=
  #["azi", "rot"]

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "spilhaus" then (some (Gen.projections.spilhaus.KEYS (α := α) : (Array String))) else none

def ADAMS_INV_TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def DEFAULT_AZI_DEG {α : Type} [Num α] : α :=
  (40.17823482 : α)

def DEFAULT_LAT0_DEG {α : Type} [Num α] : α :=
  (-49.56371678 : α)

def DEFAULT_LON0_DEG {α : Type} [Num α] : α :=
  (66.94970198 : α)

def DEFAULT_ROT_DEG {α : Type} [Num α] : α :=
  (45.0 : α)

def ELL_C {α : Type} [Num α] : (Array α) :=
  #[(-8.58691003636495e-07 : α), (2.02692115653689e-07 : α), (3.12960480765314e-05 : α), (5.30394739921063e-05 : α), (-0.0012804644680613 : α), (-0.00575574836830288 : α), (0.0914203033408211 : α)]

def ELL_C0 {α : Type} [Num α] : α :=
  (2.19174570831038 : α)

def RSQRT2 {α : Type} [Num α] : α :=
  (0.7071067811865476 : α)

structure Spilhaus (α : Type) where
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

def Spilhaus.reduced_lon {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) (lam : α) : α := Id.run do
  let .some lam0 := self.default_lam0
    | return lam
  let shifted := lam - lam0
  if self.over = true then
    return shifted
  else
    return (Gen.angle.adjlon (α := α)) shifted

def Spilhaus.restore_lon {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) (lam : α) : α :=
  match self.default_lam0 with | .some lam0 => lam + lam0 | .none => lam

def conformal_lat {α : Type} [Num α] (phi : α) (e : α) : α := Id.run do
  if Num.eq e (0.0 : α) then
    return phi
  let sphi := Num.sin phi
  let cphi := Num.cos phi
  return Num.atan (Num.sinh ((Num.asinh (sphi / cphi)) - (e * (Num.atanh (e * sphi)))))

def conformal_lat_inverse {α : Type} [Num α] (chi : α) (e : α) : (Except Gen.engine.TransformError α) := do
  if Num.eq e (0.0 : α) then
    return chi
  let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.sinhpsi2tanphi (α := α)) (Num.tan chi) e)
  let tau := t'1
  return Num.atan tau

def ell_int_5 {α : Type} [Num α] (phi : α) : α := Id.run do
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

end Gen.projections.spilhaus

end ProjModel
