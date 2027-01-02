-- Written by formal/extract from src/iso19111/alternatives.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.alternatives.AlternativeError where
  | MissingGrid (f0 : String)
  | NoOperation
  | Network
  | Fallback (f0 : Gen.engine.TransformError)
deriving Inhabited, Repr, DecidableEq

end ProjModel
