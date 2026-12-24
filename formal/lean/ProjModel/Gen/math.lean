-- Written by formal/extract from src/math.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.math.Phi2Error where
deriving Inhabited, Repr, DecidableEq

end ProjModel
