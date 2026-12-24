-- Written by formal/extract from src/projections/krovak.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.krovak.KEYS {α : Type} [Num α] : (Array String) :=
  #["czech", "alpha"]

def Gen.projections.krovak.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "krovak" | "mod_krovak" => some (Gen.projections.krovak.KEYS (α := α) : (Array String)) | _ => none

def Gen.projections.krovak.BESSEL_A {α : Type} [Num α] : α :=
  (6377397.155 : α)

def Gen.projections.krovak.BESSEL_ES {α : Type} [Num α] : α :=
  (0.006674372230614 : α)

def Gen.projections.krovak.C1 {α : Type} [Num α] : α :=
  (2.946529277e-02 : α)

def Gen.projections.krovak.C10 {α : Type} [Num α] : α :=
  (-3.689471323e-24 : α)

def Gen.projections.krovak.C2 {α : Type} [Num α] : α :=
  (2.515965696e-02 : α)

def Gen.projections.krovak.C3 {α : Type} [Num α] : α :=
  (1.193845912e-07 : α)

def Gen.projections.krovak.C4 {α : Type} [Num α] : α :=
  (-4.668270147e-07 : α)

def Gen.projections.krovak.C5 {α : Type} [Num α] : α :=
  (9.233980362e-12 : α)

def Gen.projections.krovak.C6 {α : Type} [Num α] : α :=
  (1.523735715e-12 : α)

def Gen.projections.krovak.C7 {α : Type} [Num α] : α :=
  (1.696780024e-18 : α)

def Gen.projections.krovak.C8 {α : Type} [Num α] : α :=
  (4.408314235e-18 : α)

def Gen.projections.krovak.C9 {α : Type} [Num α] : α :=
  (-8.331083518e-24 : α)

def Gen.projections.krovak.DEFAULT_LAM0 {α : Type} [Num α] : α :=
  (0.7417649320975901 : α) - (0.308341501185665 : α)

def Gen.projections.krovak.DEFAULT_PHI0 {α : Type} [Num α] : α :=
  (0.863937979737193 : α)

structure Gen.projections.krovak.Krovak (α : Type) where
  alpha : α
  k : α
  n : α
  rho0 : α
  easting_northing : Bool
  modified : Bool
  e : α
  x0 : α
  y0 : α
  shift : α
  over : Bool
  scale : α
  sin_ad : α
  cos_ad : α
  sin_s0 : α
  tan_s0 : α
  rho_num : α
  inv_alpha : α
  inv_n : α
  k_pow : α
  cgb : (Array α)
deriving Inhabited

def Gen.projections.krovak.Krovak.relative {α : Type} [Num α] (self : (Gen.projections.krovak.Krovak α)) (lam : α) : α :=
  (let lam'1 := lam - self.shift; if self.over = true then lam'1 else ((Gen.angle.adjlon (α := α)) lam'1))

def Gen.projections.krovak.X0 {α : Type} [Num α] : α :=
  (1089000.0 : α)

def Gen.projections.krovak.Y0 {α : Type} [Num α] : α :=
  (654000.0 : α)

def Gen.projections.krovak.correction {α : Type} [Num α] (xr : α) (yr : α) : (α × α) :=
  (let xr2 := xr * xr; let yr2 := yr * yr; let xr4 := xr2 * xr2; let yr4 := yr2 * yr2; let dx := ((((((((Gen.projections.krovak.C1 (α := α) : α) + ((Gen.projections.krovak.C3 (α := α) : α) * xr)) - ((Gen.projections.krovak.C4 (α := α) : α) * yr)) - ((((2.0 : α) * (Gen.projections.krovak.C6 (α := α) : α)) * xr) * yr)) + ((Gen.projections.krovak.C5 (α := α) : α) * (xr2 - yr2))) + (((Gen.projections.krovak.C7 (α := α) : α) * xr) * (xr2 - ((3.0 : α) * yr2)))) - (((Gen.projections.krovak.C8 (α := α) : α) * yr) * (((3.0 : α) * xr2) - yr2))) + (((((4.0 : α) * (Gen.projections.krovak.C9 (α := α) : α)) * xr) * yr) * (xr2 - yr2))) + ((Gen.projections.krovak.C10 (α := α) : α) * ((xr4 + yr4) - (((6.0 : α) * xr2) * yr2))); let dy := ((((((((Gen.projections.krovak.C2 (α := α) : α) + ((Gen.projections.krovak.C3 (α := α) : α) * yr)) + ((Gen.projections.krovak.C4 (α := α) : α) * xr)) + ((((2.0 : α) * (Gen.projections.krovak.C5 (α := α) : α)) * xr) * yr)) + ((Gen.projections.krovak.C6 (α := α) : α) * (xr2 - yr2))) + (((Gen.projections.krovak.C8 (α := α) : α) * xr) * (xr2 - ((3.0 : α) * yr2)))) + (((Gen.projections.krovak.C7 (α := α) : α) * yr) * (((3.0 : α) * xr2) - yr2))) - (((((4.0 : α) * (Gen.projections.krovak.C10 (α := α) : α)) * xr) * yr) * (xr2 - yr2))) + ((Gen.projections.krovak.C9 (α := α) : α) * ((xr4 + yr4) - (((6.0 : α) * xr2) * yr2))); (dx, dy))

def Gen.projections.krovak.Krovak.forward {α : Type} [Num α] (self : (Gen.projections.krovak.Krovak α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lam'1 := Gen.projections.krovak.Krovak.relative (α := α) self lam
  let gfi := Num.powf (((1.0 : α) + (self.e * (Num.sin phi))) / ((1.0 : α) - (self.e * (Num.sin phi)))) ((self.alpha * self.e) / (2.0 : α))
  let u := (2.0 : α) * ((Num.atan ((self.k * (Num.powf (Num.tan ((phi / (2.0 : α)) + (Rs.fracPi4 : α))) self.alpha)) / gfi)) - (Rs.fracPi4 : α))
  let deltav := (-lam'1) * self.alpha
  let s := Num.asin ((self.cos_ad * (Num.sin u)) + ((self.sin_ad * (Num.cos u)) * (Num.cos deltav)))
  if (Num.cos s) < (1.0e-12 : α) then
    return ((0.0 : α), (0.0 : α))
  let d := Num.asin (((Num.cos u) * (Num.sin deltav)) / (Num.cos s))
  let eps := self.n * d
  let rho := self.rho_num / (Num.powf (Num.tan ((s / (2.0 : α)) + (Rs.fracPi4 : α))) self.n)
  let mut x := rho * (Num.cos eps)
  let mut y := rho * (Num.sin eps)
  if self.modified = true then
    let xr := (x * (Gen.projections.krovak.BESSEL_A (α := α) : α)) - (Gen.projections.krovak.X0 (α := α) : α)
    let yr := (y * (Gen.projections.krovak.BESSEL_A (α := α) : α)) - (Gen.projections.krovak.Y0 (α := α) : α)
    let (dx, dy) := (Gen.projections.krovak.correction (α := α)) xr yr
    x := x - (dx / (Gen.projections.krovak.BESSEL_A (α := α) : α))
    y := y - (dy / (Gen.projections.krovak.BESSEL_A (α := α) : α))
  let t'2 := x
  x := y
  y := t'2
  if self.easting_northing = true then
    x := (-x) - (((2.0 : α) * self.x0) / (Gen.projections.krovak.BESSEL_A (α := α) : α))
    y := (-y) - (((2.0 : α) * self.y0) / (Gen.projections.krovak.BESSEL_A (α := α) : α))
  return (x * self.scale, y * self.scale)

def Gen.projections.krovak.Krovak.inverse {α : Type} [Num α] (self : (Gen.projections.krovak.Krovak α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  if self.easting_northing = true then
    x := (-x) - (((2.0 : α) * self.x0) / (Gen.projections.krovak.BESSEL_A (α := α) : α))
    y := (-y) - (((2.0 : α) * self.y0) / (Gen.projections.krovak.BESSEL_A (α := α) : α))
  let t'1 := x
  x := y
  y := t'1
  if self.modified = true then
    let xr := (x * (Gen.projections.krovak.BESSEL_A (α := α) : α)) - (Gen.projections.krovak.X0 (α := α) : α)
    let yr := (y * (Gen.projections.krovak.BESSEL_A (α := α) : α)) - (Gen.projections.krovak.Y0 (α := α) : α)
    let (dx, dy) := (Gen.projections.krovak.correction (α := α)) xr yr
    x := x + (dx / (Gen.projections.krovak.BESSEL_A (α := α) : α))
    y := y + (dy / (Gen.projections.krovak.BESSEL_A (α := α) : α))
  let rho := Num.hypot x y
  let eps := Num.atan2 y x
  let d := eps / self.sin_s0
  let s := if Num.eq rho (0.0 : α) then (Rs.fracPi2 : α) else ((2.0 : α) * ((Num.atan ((Num.powf (self.rho0 / rho) self.inv_n) * self.tan_s0)) - (Rs.fracPi4 : α)))
  let u := Num.asin ((self.cos_ad * (Num.sin s)) - ((self.sin_ad * (Num.cos s)) * (Num.cos d)))
  let deltav := Num.asin (((Num.cos s) * (Num.sin d)) / (Num.cos u))
  let lam := (-deltav) / self.alpha
  let tan_chi := self.k_pow * (Num.powf (Num.tan ((u / (2.0 : α)) + (Rs.fracPi4 : α))) self.inv_alpha)
  let chi := ((2.0 : α) * (Num.atan tan_chi)) - (Rs.fracPi2 : α)
  let phi := (Gen.projmath.auxlat_convert (α := α)) chi self.cgb
  if ¬ ((Num.isFinite phi) = true) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam + self.shift, phi)

def Gen.projections.krovak.S0 {α : Type} [Num α] : α :=
  (1.37008346281555 : α)

def Gen.projections.krovak.UQ {α : Type} [Num α] : α :=
  (1.04216856380474 : α)

def Gen.projections.krovak.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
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
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.krovak.Krovak.forward (α := α) ({ alpha := alpha, k := k, n := n, rho0 := rho0, easting_northing := !(Gen.engine.Params.flag (α := α) params "czech"), modified := modified, e := e, x0 := frame.x0, y0 := frame.y0, shift := lam0 - frame.lam0, over := frame.over, scale := (Gen.projections.krovak.BESSEL_A (α := α) : α) / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth), sin_ad := Num.sin ad, cos_ad := Num.cos ad, sin_s0 := n, tan_s0 := tan_s0, rho_num := rho0 * (Num.powf tan_s0 n), inv_alpha := (1.0 : α) / alpha, inv_n := (1.0 : α) / n, k_pow := Num.powf k ((-1.0 : α) / alpha), cgb := cgb } : (Gen.projections.krovak.Krovak α))) (Gen.projections.krovak.Krovak.inverse (α := α) ({ alpha := alpha, k := k, n := n, rho0 := rho0, easting_northing := !(Gen.engine.Params.flag (α := α) params "czech"), modified := modified, e := e, x0 := frame.x0, y0 := frame.y0, shift := lam0 - frame.lam0, over := frame.over, scale := (Gen.projections.krovak.BESSEL_A (α := α) : α) / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth), sin_ad := Num.sin ad, cos_ad := Num.cos ad, sin_s0 := n, tan_s0 := tan_s0, rho_num := rho0 * (Num.powf tan_s0 n), inv_alpha := (1.0 : α) / alpha, inv_n := (1.0 : α) / n, k_pow := Num.powf k ((-1.0 : α) / alpha), cgb := cgb } : (Gen.projections.krovak.Krovak α))))

end ProjModel
