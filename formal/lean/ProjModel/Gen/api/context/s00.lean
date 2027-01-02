-- Written by formal/extract from src/api/context.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.api.context.Cache where
  | Disabled
  | Enabled
deriving Inhabited, Repr, DecidableEq
def Gen.api.context.Cache.toIdx : Gen.api.context.Cache → Int
  | .Disabled => 0
  | .Enabled => 1

inductive Gen.api.context.Network where
  | Disabled
  | Enabled
deriving Inhabited, Repr, DecidableEq
def Gen.api.context.Network.toIdx : Gen.api.context.Network → Int
  | .Disabled => 0
  | .Enabled => 1

end ProjModel
