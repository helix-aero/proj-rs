-- Written by formal/extract from src/projections/axisswap.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.axisswap.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "axisswap" then (some #["order", "axis"]) else none

structure Gen.projections.axisswap.AxisSwap (α : Type) where
  axis : (Array Int)
  sign : (Array α)
  count : Int
  plain_swap : Bool
deriving Inhabited

def Gen.projections.axisswap.AxisSwap.affine {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) (inverse : Bool) : (Option (Gen.engine.plan.Affine α)) := Id.run do
  let mut src := #[(0 : Int), (1 : Int), (2 : Int), (3 : Int)]
  let mut mul := Array.replicate (Int.toNat (4 : Int)) (1.0 : α)
  for slot in Rs.rangeI (0 : Int) self.count do
    let (to, from') := if inverse = true then (Rs.idx self.axis slot, slot) else (slot, Rs.idx self.axis slot)
    src := Rs.setIdx src to from'
    mul := Rs.setIdx mul to (Rs.idx self.sign slot)
  return some ((Gen.engine.plan.Affine.new (α := α)) src mul)

def Gen.projections.axisswap.AxisSwap.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) : (α × α) :=
  ((1.0 : α), (0.0 : α))

def Gen.projections.axisswap.AxisSwap.permute {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) (coord : (Gen.engine.Coord α)) (inverse : Bool) : (Gen.engine.Coord α) := Id.run do
  if self.plain_swap = true then
    return ({ x := coord.y, y := coord.x, z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let input := #[coord.x, coord.y, coord.z, coord.t]
  let mut output := input
  if inverse = true then
    for slot in Rs.rangeI (0 : Int) self.count do
      output := Rs.setIdx output (Rs.idx self.axis slot) ((Rs.idx input slot) * (Rs.idx self.sign slot))
  else
    for slot in Rs.rangeI (0 : Int) self.count do
      output := Rs.setIdx output slot ((Rs.idx input (Rs.idx self.axis slot)) * (Rs.idx self.sign slot))
  return ({ x := Rs.idx output (0 : Int), y := Rs.idx output (1 : Int), z := Rs.idx output (2 : Int), t := Rs.idx output (3 : Int) } : (Gen.engine.Coord α))

def Gen.projections.axisswap.AxisSwap.forward {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.projections.axisswap.AxisSwap.permute (α := α) self coord false)

def Gen.projections.axisswap.AxisSwap.input_kind {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Gen.projections.axisswap.AxisSwap.inverse {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.projections.axisswap.AxisSwap.permute (α := α) self coord true)

def Gen.projections.axisswap.AxisSwap.output_kind {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Gen.projections.axisswap.AxisSwap.toStep {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) : (Gen.engine.Step α) where
  forward := Gen.projections.axisswap.AxisSwap.forward (α := α) self
  inverse := Gen.projections.axisswap.AxisSwap.inverse (α := α) self
  input_kind := Gen.projections.axisswap.AxisSwap.input_kind (α := α) self
  output_kind := Gen.projections.axisswap.AxisSwap.output_kind (α := α) self

end ProjModel
