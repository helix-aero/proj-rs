-- Written by formal/extract from src/projections/patterson.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.patterson.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "patterson" then (some #[]) else none

def Gen.projections.patterson.K1 {α : Type} [Num α] : α :=
  (1.0148 : α)

def Gen.projections.patterson.C1 {α : Type} [Num α] : α :=
  (Gen.projections.patterson.K1 (α := α) : α)

def Gen.projections.patterson.K2 {α : Type} [Num α] : α :=
  (0.23185 : α)

def Gen.projections.patterson.C2 {α : Type} [Num α] : α :=
  (5.0 : α) * (Gen.projections.patterson.K2 (α := α) : α)

def Gen.projections.patterson.K3 {α : Type} [Num α] : α :=
  (-0.14499 : α)

def Gen.projections.patterson.C3 {α : Type} [Num α] : α :=
  (7.0 : α) * (Gen.projections.patterson.K3 (α := α) : α)

def Gen.projections.patterson.K4 {α : Type} [Num α] : α :=
  (0.02406 : α)

def Gen.projections.patterson.C4 {α : Type} [Num α] : α :=
  (9.0 : α) * (Gen.projections.patterson.K4 (α := α) : α)

def Gen.projections.patterson.EPS11 {α : Type} [Num α] : α :=
  (1.0e-11 : α)

def Gen.projections.patterson.MAX_Y {α : Type} [Num α] : α :=
  (1.790857183 : α)

structure Gen.projections.patterson.Patterson where
deriving Inhabited, Repr, DecidableEq

def Gen.projections.patterson.Patterson.forward {α : Type} [Num α] (self : Gen.projections.patterson.Patterson) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi2 := phi * phi; let y := phi * ((Gen.projections.patterson.K1 (α := α) : α) + ((phi2 * phi2) * ((Gen.projections.patterson.K2 (α := α) : α) + (phi2 * ((Gen.projections.patterson.K3 (α := α) : α) + ((Gen.projections.patterson.K4 (α := α) : α) * phi2)))))); .ok (lam, y))

def Gen.projections.patterson.Patterson.inverse {α : Type} [Num α] (self : Gen.projections.patterson.Patterson) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

end ProjModel
