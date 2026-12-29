-- Written by formal/extract from src/projections/robin.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.robin.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.robin.Robin.forward {α : Type} [Num α] (self : Gen.projections.robin.Robin) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut width := Num.abs phi
  if (Num.isNan width) = true then
    throw Gen.engine.TransformError.OutsideDomain
  let mut index := Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (Num.floor ((width * (Gen.projections.robin.C1 (α := α) : α)) + (1.0e-15 : α)))
  if index < (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  if index ≥ (Gen.projections.robin.NODES (α := α) : Int) then
    index := (Gen.projections.robin.NODES (α := α) : Int)
  width := (Gen.projections.robin.RAD_TO_DEG (α := α) : α) * (width - ((Gen.projections.robin.RC1 (α := α) : α) * (Num.ofInt index : α)))
  let x := (((Gen.projections.robin.poly (α := α)) (Rs.idx (Gen.projections.robin.X (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)) width) * (Gen.projections.robin.FXC (α := α) : α)) * lam
  let mut y := ((Gen.projections.robin.poly (α := α)) (Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)) width) * (Gen.projections.robin.FYC (α := α) : α)
  if phi < (0.0 : α) then
    y := -y
  return (x, y)

@[nospecialize] def Gen.projections.robin.Robin.inverse {α : Type} [Num α] (self : Gen.projections.robin.Robin) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := x / (Gen.projections.robin.FXC (α := α) : α)
  let mut phi := Num.abs (y / (Gen.projections.robin.FYC (α := α) : α))
  if phi ≥ (1.0 : α) then
    if phi > (Gen.projections.robin.ONEEPS (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    phi := if y < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
    lam := lam / (Rs.idx (Gen.projections.robin.X (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 (Gen.projections.robin.NODES (α := α) : Int))).c0
    let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.half_turn (α := α)) lam)
    let lam'2 := t'1
    return (lam'2, phi)
  let mut index := Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (Num.floor (phi * (Num.ofInt (Gen.projections.robin.NODES (α := α) : Int) : α)))
  if (index < (0 : Int)) ∨ (index ≥ (Gen.projections.robin.NODES (α := α) : Int)) then
    throw Gen.engine.TransformError.OutsideDomain
  for _ in [0:Rs.loopFuel] do
    if (Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)).c0 > phi then
      index := index - (1 : Int)
    else
      if (Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 (index + (1 : Int)))).c0 ≤ phi then
        index := index + (1 : Int)
      else
        break
    if ¬ ((decide ((0 : Int) ≤ index) && decide (index < (Gen.projections.robin.NODES (α := α) : Int))) = true) then
      throw Gen.engine.TransformError.OutsideDomain
  let row := Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)
  let mut t := ((5.0 : α) * (phi - row.c0)) / ((Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 (index + (1 : Int)))).c0 - row.c0)
  let mut guard := (100 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let step := (((Gen.projections.robin.poly (α := α)) row t) - phi) / ((Gen.projections.robin.slope (α := α)) row t)
    t := t - step
    if (Num.abs step) < (1.0e-10 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  phi := (((5.0 : α) * (Num.ofInt index : α)) + t) * (Gen.projections.robin.DEG (α := α) : α)
  if y < (0.0 : α) then
    phi := -phi
  lam := lam / ((Gen.projections.robin.poly (α := α)) (Rs.idx (Gen.projections.robin.X (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)) t)
  let t'3 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.half_turn (α := α)) lam)
  let lam'4 := t'3
  return (lam'4, phi)

@[nospecialize] def Gen.projections.robin.Robin.toKernel {α : Type} [Num α] (self : Gen.projections.robin.Robin) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.robin.Robin.forward (α := α) self, inverse := Gen.projections.robin.Robin.inverse (α := α) self }
  base

end ProjModel
