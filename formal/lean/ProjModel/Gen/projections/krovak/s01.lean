-- Written by formal/extract from src/projections/krovak.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.krovak.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.krovak.Krovak.forward {α : Type} [Num α] (self : (Gen.projections.krovak.Krovak α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let gfi := Num.powf (((1.0 : α) + (self.e * (Num.sin phi))) / ((1.0 : α) - (self.e * (Num.sin phi)))) ((self.alpha * self.e) / (2.0 : α))
  let u := (2.0 : α) * ((Num.atan ((self.k * (Num.powf (Num.tan ((phi / (2.0 : α)) + (Rs.fracPi4 : α))) self.alpha)) / gfi)) - (Rs.fracPi4 : α))
  let deltav := (-lam) * self.alpha
  let s := Num.asin ((self.cos_ad * (Num.sin u)) + ((self.sin_ad * (Num.cos u)) * (Num.cos deltav)))
  if (Num.cos s) < (1.0e-12 : α) then
    return ((0.0 : α), (0.0 : α))
  let d := (Gen.projections.krovak.asin_side (α := α)) (((Num.cos u) * (Num.sin deltav)) / (Num.cos s)) (((self.cos_ad * (Num.cos u)) * (Num.cos deltav)) - (self.sin_ad * (Num.sin u)))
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
  let t'1 := x
  x := y
  y := t'1
  if self.easting_northing = true then
    x := (-x) - (((2.0 : α) * self.x0) / (Gen.projections.krovak.BESSEL_A (α := α) : α))
    y := (-y) - (((2.0 : α) * self.y0) / (Gen.projections.krovak.BESSEL_A (α := α) : α))
  return (x, y)

@[nospecialize] def Gen.projections.krovak.Krovak.inverse {α : Type} [Num α] (self : (Gen.projections.krovak.Krovak α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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
  let deltav := (Gen.projections.krovak.asin_side (α := α)) (((Num.cos s) * (Num.sin d)) / (Num.cos u)) (((self.cos_ad * (Num.cos s)) * (Num.cos d)) + (self.sin_ad * (Num.sin s)))
  let lam := (-deltav) / self.alpha
  let tan_chi := self.k_pow * (Num.powf (Num.tan ((u / (2.0 : α)) + (Rs.fracPi4 : α))) self.inv_alpha)
  let chi := ((2.0 : α) * (Num.atan tan_chi)) - (Rs.fracPi2 : α)
  let phi := (Gen.projmath.auxlat_convert (α := α)) chi self.cgb
  if ¬ ((Num.isFinite phi) = true) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, phi)

@[nospecialize] def Gen.projections.krovak.Krovak.toKernel {α : Type} [Num α] (self : (Gen.projections.krovak.Krovak α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.krovak.Krovak.forward (α := α) self, inverse := Gen.projections.krovak.Krovak.inverse (α := α) self }
  base

end ProjModel
