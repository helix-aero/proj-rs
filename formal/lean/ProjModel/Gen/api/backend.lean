-- Written by formal/extract from src/api/backend.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.api.backend

inductive Backend where
  | Auto
  | Scalar
deriving Inhabited, Repr, DecidableEq
def Backend.toIdx : Backend → Int
  | .Auto => 0
  | .Scalar => 1

end Gen.api.backend

end ProjModel
