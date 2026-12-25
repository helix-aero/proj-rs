-- Written by formal/extract from src/projections/models/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.projections.models.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.resolve {α : Type} [Num α] (name : String) : (Except Gen.engine.CreateError String) := do
  let name'1 := ((Gen.projections.models.cdn_name (α := α)) name).getD name
  if ((Rs.startsWith name'1 (Rs.pStr "http://")) = true) ∨ ((Rs.startsWith name'1 (Rs.pStr "https://")) = true) then
    throw (Gen.engine.CreateError.IllegalValue "file")
  Rs.okOr ((Gen.gridpath.resolve (α := α)) name'1) (Gen.engine.CreateError.IllegalValue "file")

end ProjModel
