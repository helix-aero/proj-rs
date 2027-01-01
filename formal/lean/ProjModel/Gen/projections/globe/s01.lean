-- Written by formal/extract from src/projections/globe.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.globe.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.globe.on_globe {α : Type} [Num α] (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs phi) > ((Rs.fracPi2 : α) + (Gen.projections.globe.ROUNDING (α := α) : α)) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, Rs.clampF phi (-(Rs.fracPi2 : α)) (Rs.fracPi2 : α))

end ProjModel
