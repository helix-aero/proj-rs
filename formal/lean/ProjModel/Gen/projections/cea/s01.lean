-- Written by formal/extract from src/projections/cea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.cea.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.cea.Cea.forward {α : Type} [Num α] (self : (Gen.projections.cea.Cea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let x := self.k0 * lam; let y := if self.ellips = true then (((0.5 : α) * ((Gen.projmath.authalic_q (α := α)) (Num.sin phi) self.e self.one_es)) / self.k0) else ((Num.sin phi) / self.k0); .ok (x, y))

@[nospecialize] def Gen.projections.cea.Cea.inverse {α : Type} [Num α] (self : (Gen.projections.cea.Cea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let lam := x / self.k0
  if self.ellips = true then
    let beta := Num.asin ((((2.0 : α) * y) * self.k0) / self.qp)
    let phi := (Gen.projmath.authalic_inverse (α := α)) beta self.n self.e self.es self.one_es self.qp
    return (lam, phi)
  y := y * self.k0
  let t := Num.abs y
  if (t - (Gen.projections.cea.EPS (α := α) : α)) > (1.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let phi := if t ≥ (1.0 : α) then (if y < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)) else (Num.asin y)
  return (lam, phi)

@[nospecialize] def Gen.projections.cea.Cea.toKernel {α : Type} [Num α] (self : (Gen.projections.cea.Cea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.cea.Cea.forward (α := α) self, inverse := Gen.projections.cea.Cea.inverse (α := α) self }
  base

end ProjModel
