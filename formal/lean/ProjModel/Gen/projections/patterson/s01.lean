-- Written by formal/extract from src/projections/patterson.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.patterson.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.patterson.Patterson.forward {α : Type} [Num α] (self : Gen.projections.patterson.Patterson) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi2 := phi * phi; let y := phi * ((Gen.projections.patterson.K1 (α := α) : α) + ((phi2 * phi2) * ((Gen.projections.patterson.K2 (α := α) : α) + (phi2 * ((Gen.projections.patterson.K3 (α := α) : α) + ((Gen.projections.patterson.K4 (α := α) : α) * phi2)))))); .ok (lam, y))

@[nospecialize] def Gen.projections.patterson.Patterson.inverse {α : Type} [Num α] (self : Gen.projections.patterson.Patterson) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let mut yc := y
  if y > (Gen.projections.patterson.MAX_Y (α := α) : α) then
    y := (Gen.projections.patterson.MAX_Y (α := α) : α)
  else
    if y < (-(Gen.projections.patterson.MAX_Y (α := α) : α)) then
      y := -(Gen.projections.patterson.MAX_Y (α := α) : α)
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (100 : Int) do
    let y2 := yc * yc
    let y4 := y2 * y2
    let f := (yc * ((Gen.projections.patterson.K1 (α := α) : α) + (y4 * ((Gen.projections.patterson.K2 (α := α) : α) + (y2 * ((Gen.projections.patterson.K3 (α := α) : α) + ((Gen.projections.patterson.K4 (α := α) : α) * y2))))))) - y
    let fder := (Gen.projections.patterson.C1 (α := α) : α) + (y4 * ((Gen.projections.patterson.C2 (α := α) : α) + (y2 * ((Gen.projections.patterson.C3 (α := α) : α) + ((Gen.projections.patterson.C4 (α := α) : α) * y2)))))
    let tol := f / fder
    yc := yc - tol
    if (Num.abs tol) < (Gen.projections.patterson.EPS11 (α := α) : α) then
      converged := true
      break
  if converged = true then
    return (x, yc)
  else
    throw Gen.engine.TransformError.OutsideDomain

@[nospecialize] def Gen.projections.patterson.Patterson.toKernel {α : Type} [Num α] (self : Gen.projections.patterson.Patterson) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.patterson.Patterson.forward (α := α) self, inverse := Gen.projections.patterson.Patterson.inverse (α := α) self }
  base

end ProjModel
