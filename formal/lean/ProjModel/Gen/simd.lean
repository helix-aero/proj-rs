-- Written by formal/extract from src/simd/mod.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

opaque Gen.simd.batch_path {α : Type} [Num α] : String

def Gen.simd.has_lanes {α : Type} [Num α] : Bool :=
  decide ((Gen.simd.batch_path (α := α)) ≠ "scalar")

end ProjModel
