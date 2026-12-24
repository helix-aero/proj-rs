-- Written by formal/extract from src/info.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.info

structure Corner (α : Type) where
  lon : α
  lat : α
deriving Inhabited

end Gen.info

end ProjModel
