-- Written by formal/extract from src/projections/lagrng.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.lagrng.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.lagrng.Lagrange.forward {α : Type} [Num α] (self : (Gen.projections.lagrng.Lagrange α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

@[nospecialize] def Gen.projections.lagrng.Lagrange.inverse {α : Type} [Num α] (self : (Gen.projections.lagrng.Lagrange α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

@[nospecialize] def Gen.projections.lagrng.Lagrange.toKernel {α : Type} [Num α] (self : (Gen.projections.lagrng.Lagrange α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.lagrng.Lagrange.forward (α := α) self, inverse := Gen.projections.lagrng.Lagrange.inverse (α := α) self }
  base

end ProjModel
