-- Written by formal/extract from src/file_api.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside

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

structure Gen.file_api.FileApi (α : Type) where
  open' : (String → Gen.file_api.FileAccess → (Except Gen.outside.IoError Gen.outside.File))
  exists' : (String → Bool)
  mkdir : (String → (Except Gen.outside.IoError Unit))
  unlink : (String → (Except Gen.outside.IoError Unit))
  rename : (String → String → (Except Gen.outside.IoError Unit))
deriving Inhabited

end ProjModel
