-- Written by formal/extract from src/context.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.context.DatabaseSource where
  | Embedded
  | File (f0 : String)
deriving Inhabited, Repr, DecidableEq

end ProjModel
