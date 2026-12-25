-- Written by formal/extract from src/iso19111/shared.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.shared.Scope where
  registered_before : Int
deriving Inhabited, Repr, DecidableEq

end ProjModel
