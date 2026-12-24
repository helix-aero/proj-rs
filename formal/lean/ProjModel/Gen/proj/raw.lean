-- Written by formal/extract from src/proj/raw.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.proj.raw

inductive PairError where
  | Step (f0 : Gen.engine.TransformError)
  | NoOperation
deriving Inhabited, Repr, DecidableEq

end Gen.proj.raw

end ProjModel
