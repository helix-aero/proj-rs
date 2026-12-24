-- Written by formal/extract from src/api/context.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.api.context

inductive Cache where
  | Disabled
  | Enabled
deriving Inhabited, Repr, DecidableEq
def Cache.toIdx : Cache → Int
  | .Disabled => 0
  | .Enabled => 1

inductive Network where
  | Disabled
  | Enabled
deriving Inhabited, Repr, DecidableEq
def Network.toIdx : Network → Int
  | .Disabled => 0
  | .Enabled => 1

end Gen.api.context

end ProjModel
