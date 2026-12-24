-- Written by formal/extract from src/datadir.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.datadir

inductive Os where
  | Windows
  | Apple
  | Unix
deriving Inhabited, Repr, DecidableEq
def Os.toIdx : Os → Int
  | .Windows => 0
  | .Apple => 1
  | .Unix => 2

end Gen.datadir

end ProjModel
