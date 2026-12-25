-- Written by formal/extract from src/proj/raw.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj.raw.PairError where
  | Step (f0 : Gen.engine.TransformError)
  | NoOperation
deriving Inhabited, Repr, DecidableEq

end ProjModel
