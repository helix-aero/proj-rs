-- Written by formal/extract from src/projections/lagrng.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.lagrng.KEYS {α : Type} [Num α] : (Array String) :=
  #["W", "lat_1"]

def Gen.projections.lagrng.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "lagrng" then (some (Gen.projections.lagrng.KEYS (α := α) : (Array String))) else none

structure Gen.projections.lagrng.Lagrange (α : Type) where
  a1 : α
  a2 : α
  hrw : α
  hw : α
  rw : α
  w : α
deriving Inhabited

def Gen.projections.lagrng.TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.lagrng.Lagrange.forward {α : Type} [Num α] (self : (Gen.projections.lagrng.Lagrange α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := lam
  let sin_phi := Num.sin phi
  if (Num.abs ((Num.abs sin_phi) - (1.0 : α))) < (Gen.projections.lagrng.TOL (α := α) : α) then
    return ((0.0 : α), if phi < (0.0 : α) then (-2.0 : α) else (2.0 : α))
  let v := self.a1 * (Num.powf (((1.0 : α) + sin_phi) / ((1.0 : α) - sin_phi)) self.hrw)
  lam := lam * self.rw
  let c := ((0.5 : α) * (v + ((1.0 : α) / v))) + (Num.cos lam)
  if c < (Gen.projections.lagrng.TOL (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  return (((2.0 : α) * (Num.sin lam)) / c, (v - ((1.0 : α) / v)) / c)

def Gen.projections.lagrng.Lagrange.inverse {α : Type} [Num α] (self : (Gen.projections.lagrng.Lagrange α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs ((Num.abs y) - (2.0 : α))) < (Gen.projections.lagrng.TOL (α := α) : α) then
    return ((0.0 : α), if y < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α))
  let x2 := x * x
  let y2p := (2.0 : α) + y
  let y2m := (2.0 : α) - y
  let c := (y2p * y2m) - x2
  if (Num.abs c) < (Gen.projections.lagrng.TOL (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let phi := ((2.0 : α) * (Num.atan (Num.powf (((y2p * y2p) + x2) / (self.a2 * ((y2m * y2m) + x2))) self.hw))) - (Rs.fracPi2 : α)
  return (self.w * (Num.atan2 ((4.0 : α) * x) c), phi)

def Gen.projections.lagrng.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "lagrng" then
    return none
  let t'1 ← Gen.engine.Params.number (α := α) params "W"
  let w := t'1.getD (2.0 : α)
  if w ≤ (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for W: it should be > 0")
  let hw := (0.5 : α) * w
  let rw := (1.0 : α) / w
  let hrw := (0.5 : α) * rw
  let t'2 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let sin_phi1 := Num.sin (t'2.getD (0.0 : α))
  if (Num.abs ((Num.abs sin_phi1) - (1.0 : α))) < (Gen.projections.lagrng.TOL (α := α) : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1: |lat_1| should be < 90°")
  let a1 := Num.powf (((1.0 : α) - sin_phi1) / ((1.0 : α) + sin_phi1)) hrw
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.lagrng.Lagrange.forward (α := α) ({ a1 := a1, a2 := a1 * a1, hrw := hrw, hw := hw, rw := rw, w := w } : (Gen.projections.lagrng.Lagrange α))) (Gen.projections.lagrng.Lagrange.inverse (α := α) ({ a1 := a1, a2 := a1 * a1, hrw := hrw, hw := hw, rw := rw, w := w } : (Gen.projections.lagrng.Lagrange α))))

end ProjModel
