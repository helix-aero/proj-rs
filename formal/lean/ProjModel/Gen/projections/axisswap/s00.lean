-- Written by formal/extract from src/projections/axisswap.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.axisswap.AxisSwap (α : Type) where
  axis : (Array Int)
  sign : (Array α)
  count : Int
  plain_swap : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.axisswap.AxisSwap.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) : (α × α) :=
  ((1.0 : α), (0.0 : α))

@[nospecialize] def Gen.projections.axisswap.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "axisswap" then (some #["order", "axis"]) else none

end ProjModel
