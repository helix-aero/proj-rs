-- Written by formal/extract from src/projections/geos.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.geos.KEYS {α : Type} [Num α] : (Array String) :=
  #["h", "sweep"]

def Gen.projections.geos.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "geos" then (some (Gen.projections.geos.KEYS (α := α) : (Array String))) else none

structure Gen.projections.geos.Geos (α : Type) where
  radius_p : α
  radius_p2 : α
  radius_p_inv2 : α
  radius_g : α
  radius_g_1 : α
  c : α
  flip_axis : Bool
  ellips : Bool
deriving Inhabited

def Gen.projections.geos.Geos.forward {α : Type} [Num α] (self : (Gen.projections.geos.Geos α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.geos.Geos.inverse {α : Type} [Num α] (self : (Gen.projections.geos.Geos α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.geos.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "geos" then
    return none
  let mut t'1 : Bool := default
  match Gen.engine.Params.text (α := α) params "sweep" with
  | .none =>
    t'1 := false
  | .some "x" =>
    t'1 := true
  | .some "y" =>
    t'1 := false
  | .some _ =>
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for sweep: it should be equal to x or y.")
  let flip_axis := t'1
  let t'2 ← Gen.engine.Params.number (α := α) params "h"
  let radius_g_1 := (t'2.getD (0.0 : α)) / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)
  if (radius_g_1 ≤ (0.0 : α)) ∨ (radius_g_1 > (1.0e10 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for h.")
  let ellips := decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α))
  let one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.geos.Geos.forward (α := α) ({ radius_p := if ellips = true then (Num.sqrt one_es) else (1.0 : α), radius_p2 := if ellips = true then one_es else (1.0 : α), radius_p_inv2 := if ellips = true then ((1.0 : α) / one_es) else (1.0 : α), radius_g := (1.0 : α) + radius_g_1, radius_g_1 := radius_g_1, c := (((1.0 : α) + radius_g_1) * ((1.0 : α) + radius_g_1)) - (1.0 : α), flip_axis := flip_axis, ellips := ellips } : (Gen.projections.geos.Geos α))) (Gen.projections.geos.Geos.inverse (α := α) ({ radius_p := if ellips = true then (Num.sqrt one_es) else (1.0 : α), radius_p2 := if ellips = true then one_es else (1.0 : α), radius_p_inv2 := if ellips = true then ((1.0 : α) / one_es) else (1.0 : α), radius_g := (1.0 : α) + radius_g_1, radius_g_1 := radius_g_1, c := (((1.0 : α) + radius_g_1) * ((1.0 : α) + radius_g_1)) - (1.0 : α), flip_axis := flip_axis, ellips := ellips } : (Gen.projections.geos.Geos α))))

end ProjModel
