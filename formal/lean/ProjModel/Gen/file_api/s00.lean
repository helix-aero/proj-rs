-- Written by formal/extract from src/file_api.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.file_api.FileAccess where
  | ReadOnly
  | ReadUpdate
  | Create
deriving Inhabited, Repr, DecidableEq
def Gen.file_api.FileAccess.toIdx : Gen.file_api.FileAccess → Int
  | .ReadOnly => 0
  | .ReadUpdate => 1
  | .Create => 2

end ProjModel
