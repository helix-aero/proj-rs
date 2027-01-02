-- Written by formal/extract from src/projections/cass.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.cass.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.cass.Cass.forward {α : Type} [Num α] (self : (Gen.projections.cass.Cass α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if self.meridian.isNone = true then
    let x := Num.asin ((Num.cos phi) * (Num.sin lam))
    let y := (Num.atan2 (Num.tan phi) (Num.cos lam)) - self.phi0
    return (x, y)
  return Gen.projections.cass.Cass.forward_ellipsoid (α := α) self lam phi

end ProjModel
