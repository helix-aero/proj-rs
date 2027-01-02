-- Written by formal/extract from src/api/backend.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.api.backend.Backend where
  | Auto
  | Scalar
deriving Inhabited, Repr, DecidableEq
def Gen.api.backend.Backend.toIdx : Gen.api.backend.Backend → Int
  | .Auto => 0
  | .Scalar => 1

end ProjModel
