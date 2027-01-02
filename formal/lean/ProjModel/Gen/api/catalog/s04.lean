-- Written by formal/extract from src/api/catalog.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.context.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.api.catalog.CrsCatalog (α : Type) where
  context : (Gen.api.context.Context α)
deriving Inhabited

end ProjModel
