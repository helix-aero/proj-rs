-- Written by formal/extract from src/file_api.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.file_api

inductive FileAccess where
  | ReadOnly
  | ReadUpdate
  | Create
deriving Inhabited, Repr, DecidableEq
def FileAccess.toIdx : FileAccess → Int
  | .ReadOnly => 0
  | .ReadUpdate => 1
  | .Create => 2

end Gen.file_api

end ProjModel
