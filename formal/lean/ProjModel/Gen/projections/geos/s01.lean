-- Written by formal/extract from src/projections/geos.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.geos.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.geos.Geos.forward {α : Type} [Num α] (self : (Gen.projections.geos.Geos α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  let mut t'1 : (α × α × α) := default
  if self.ellips = true then
    phi := Num.atan (self.radius_p2 * (Num.tan phi))
    let r := self.radius_p / (Num.hypot (self.radius_p * (Num.cos phi)) (Num.sin phi))
    let vx := (r * (Num.cos lam)) * (Num.cos phi)
    let vy := (r * (Num.sin lam)) * (Num.cos phi)
    let vz := r * (Num.sin phi)
    if ((((self.radius_g - vx) * vx) - (vy * vy)) - ((vz * vz) * self.radius_p_inv2)) < (0.0 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    t'1 := (vx, vy, vz)
  else
    let tmp := Num.cos phi
    t'1 := ((Num.cos lam) * tmp, (Num.sin lam) * tmp, Num.sin phi)
  let (vx, vy, vz) := t'1
  let tmp := self.radius_g - vx
  let (x, y) := if self.flip_axis = true then (self.radius_g_1 * (Num.atan (vy / (Num.hypot vz tmp))), self.radius_g_1 * (Num.atan (vz / tmp))) else (self.radius_g_1 * (Num.atan (vy / tmp)), self.radius_g_1 * (Num.atan (vz / (Num.hypot vy tmp))))
  return (x, y)

@[nospecialize] def Gen.projections.geos.Geos.inverse {α : Type} [Num α] (self : (Gen.projections.geos.Geos α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let vx0 := (-1.0 : α)
  let (vy, vz) := if self.flip_axis = true then (let vz := Num.tan (y / self.radius_g_1); ((Num.tan (x / self.radius_g_1)) * (Num.sqrt ((1.0 : α) + (vz * vz))), vz)) else (let vy := Num.tan (x / self.radius_g_1); (vy, (Num.tan (y / self.radius_g_1)) * (Num.sqrt ((1.0 : α) + (vy * vy)))))
  let a := if self.ellips = true then (let scaled := vz / self.radius_p; ((vy * vy) + (scaled * scaled)) + (vx0 * vx0)) else (((vy * vy) + (vz * vz)) + (vx0 * vx0))
  let b := ((2.0 : α) * self.radius_g) * vx0
  let det := (b * b) - (((4.0 : α) * a) * self.c)
  if det < (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let k := ((-b) - (Num.sqrt det)) / ((2.0 : α) * a)
  let vx := self.radius_g + (k * vx0)
  let vy'1 := vy * k
  let vz'2 := vz * k
  let lam := Num.atan2 vy'1 vx
  let phi := if self.ellips = true then (Num.atan ((self.radius_p_inv2 * vz'2) / (Num.hypot vx vy'1))) else (Num.atan (vz'2 / (Num.hypot vx vy'1)))
  return (lam, phi)

@[nospecialize] def Gen.projections.geos.Geos.toKernel {α : Type} [Num α] (self : (Gen.projections.geos.Geos α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.geos.Geos.forward (α := α) self, inverse := Gen.projections.geos.Geos.inverse (α := α) self }
  base

end ProjModel
