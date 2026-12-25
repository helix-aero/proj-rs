-- Written by formal/extract from src/simd/mod.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[noinline, nospecialize] def Gen.simd.batch_path.hit {α : Type} [Num α] : String :=
  dbgTrace "opaque simd::batch_path" fun _ => default
@[implemented_by Gen.simd.batch_path.hit] opaque Gen.simd.batch_path {α : Type} [Num α] : String

@[nospecialize] def Gen.simd.has_lanes {α : Type} [Num α] : Bool :=
  decide ((Gen.simd.batch_path (α := α)) ≠ "scalar")

end ProjModel
