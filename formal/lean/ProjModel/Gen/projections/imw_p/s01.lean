-- Written by formal/extract from src/projections/imw_p.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.imw_p.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.imw_p.Imw.forward {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x, y, _) := Gen.projections.imw_p.Imw.locate (α := α) self lam phi; .ok (x, y))

end ProjModel
