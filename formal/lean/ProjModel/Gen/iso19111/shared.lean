-- Written by formal/extract from src/iso19111/shared.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.shared

structure Scope where
  registered_before : Int
deriving Inhabited, Repr, DecidableEq

end Gen.iso19111.shared

end ProjModel
