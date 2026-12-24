-- Written by formal/extract from src/projections/models/json.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.models.json

def MAX_DEPTH {α : Type} [Num α] : Int :=
  (64 : Int)

structure Parser where
  bytes : (Array Int)
  index : Int
deriving Inhabited, Repr, DecidableEq

end Gen.projections.models.json

end ProjModel
