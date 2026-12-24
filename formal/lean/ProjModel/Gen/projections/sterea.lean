-- Written by formal/extract from src/projections/sterea.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.errno
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.sterea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "sterea" then (some #[]) else none

structure Gen.projections.sterea.Gauss (α : Type) where
  c : α
  k : α
  e : α
  ratexp : α
  inv_c : α
  cgb : (Array α)
deriving Inhabited

def Gen.projections.sterea.srat {α : Type} [Num α] (esinp : α) (ratexp : α) : α :=
  Num.powf (((1.0 : α) - esinp) / ((1.0 : α) + esinp)) ratexp

def Gen.projections.sterea.Gauss.forward {α : Type} [Num α] (self : (Gen.projections.sterea.Gauss α)) (lam : α) (phi : α) : (α × α) :=
  (let phi'1 := ((2.0 : α) * (Num.atan ((self.k * (Num.powf (Num.tan (((0.5 : α) * phi) + (Rs.fracPi4 : α))) self.c)) * ((Gen.projections.sterea.srat (α := α)) (self.e * (Num.sin phi)) self.ratexp)))) - (Rs.fracPi2 : α); (self.c * lam, phi'1))

def Gen.projections.sterea.Gauss.inverse {α : Type} [Num α] (self : (Gen.projections.sterea.Gauss α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let tan_conformal := Num.powf ((Num.tan (((0.5 : α) * phi) + (Rs.fracPi4 : α))) / self.k) self.inv_c
  let conformal := ((2.0 : α) * (Num.atan tan_conformal)) - (Rs.fracPi2 : α)
  let phi'1 := (Gen.projmath.auxlat_convert (α := α)) conformal self.cgb
  if ¬ ((Num.isFinite phi'1) = true) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam / self.c, phi'1)

structure Gen.projections.sterea.Sterea (α : Type) where
  gauss : (Gen.projections.sterea.Gauss α)
  sinc0 : α
  cosc0 : α
  r2 : α
  k0 : α
deriving Inhabited

def Gen.projections.sterea.Sterea.forward {α : Type} [Num α] (self : (Gen.projections.sterea.Sterea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let (lam'1, phi'2) := Gen.projections.sterea.Gauss.forward (α := α) self.gauss lam phi
  let sinc := Num.sin phi'2
  let cosc := Num.cos phi'2
  let cosl := Num.cos lam'1
  let denom := ((1.0 : α) + (self.sinc0 * sinc)) + ((self.cosc0 * cosc) * cosl)
  if Num.eq denom (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let k := (self.k0 * self.r2) / denom
  return ((k * cosc) * (Num.sin lam'1), k * ((self.cosc0 * sinc) - ((self.sinc0 * cosc) * cosl)))

def Gen.projections.sterea.Sterea.inverse {α : Type} [Num α] (self : (Gen.projections.sterea.Sterea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  x := x / self.k0
  y := y / self.k0
  let rho := Num.hypot x y
  let (lam, phi) := if ¬ Num.eq rho (0.0 : α) then (let c := (2.0 : α) * (Num.atan2 rho self.r2); let sinc := Num.sin c; let cosc := Num.cos c; let phi := Num.asin ((cosc * self.sinc0) + (((y * sinc) * self.cosc0) / rho)); let lam := Num.atan2 (x * sinc) (((rho * self.cosc0) * cosc) - ((y * self.sinc0) * sinc)); (lam, phi)) else ((0.0 : α), Num.atan2 self.sinc0 self.cosc0)
  Gen.projections.sterea.Gauss.inverse (α := α) self.gauss lam phi

def Gen.projections.sterea.gauss_failure {α : Type} [Num α] : Gen.engine.CreateError :=
  (Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_OTHER (α := α) : Int) ""

def Gen.projections.sterea.gauss_ini {α : Type} [Num α] (e : α) (n : α) (phi0 : α) : (Except Gen.engine.CreateError ((Gen.projections.sterea.Gauss α) × α × α)) := do
  let es := e * e
  let sphi := Num.sin phi0
  let cphi := Num.cos phi0
  let cphi2 := cphi * cphi
  let rc := (Num.sqrt ((1.0 : α) - es)) / ((1.0 : α) - ((es * sphi) * sphi))
  let c := Num.sqrt ((1.0 : α) + (((es * cphi2) * cphi2) / ((1.0 : α) - es)))
  if Num.eq c (0.0 : α) then
    throw (Gen.projections.sterea.gauss_failure (α := α))
  let chi := Num.asin (sphi / c)
  let ratexp := ((0.5 : α) * c) * e
  let srat_val := (Gen.projections.sterea.srat (α := α)) (e * sphi) ratexp
  if Num.eq srat_val (0.0 : α) then
    throw (Gen.projections.sterea.gauss_failure (α := α))
  let k := if (((0.5 : α) * phi0) + (Rs.fracPi4 : α)) < (1.0e-10 : α) then ((1.0 : α) / srat_val) else ((Num.tan (((0.5 : α) * chi) + (Rs.fracPi4 : α))) / ((Num.powf (Num.tan (((0.5 : α) * phi0) + (Rs.fracPi4 : α))) c) * srat_val))
  let cgb : (Array α) := ((Gen.projmath.auxlat_coeffs (α := α)) n Gen.projmath.AuxLat.Conformal Gen.projmath.AuxLat.Geographic).getD default
  let inv_c := (1.0 : α) / c
  return (({ c := c, k := k, e := e, ratexp := ratexp, inv_c := inv_c, cgb := cgb } : (Gen.projections.sterea.Gauss α)), chi, rc)

def Gen.projections.sterea.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "sterea" then
    return none
  let t'1 ← (Gen.projections.sterea.gauss_ini (α := α)) (Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth) frame.phi0
  let (gauss, chi, radius) := t'1
  let kernel := ({ gauss := gauss, sinc0 := Num.sin chi, cosc0 := Num.cos chi, r2 := (2.0 : α) * radius, k0 := frame.k0 } : (Gen.projections.sterea.Sterea α))
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.sterea.Sterea.forward (α := α) kernel) (Gen.projections.sterea.Sterea.inverse (α := α) kernel))

end ProjModel
