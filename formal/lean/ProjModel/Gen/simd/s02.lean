-- Written by formal/extract from src/simd/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.simd.neon.s01
import ProjModel.Gen.simd.v4.s01
import ProjModel.Gen.simd.v8.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.batch_path {α : Type} [Num α] : String := Id.run do
  if True then
    if True then
      if (Gen.simd.v8.Avx512.detect (α := α)).isSome = true then
        return "avx512"
      if (Gen.simd.v4.Avx2.detect (α := α)).isSome = true then
        return "avx2"
    if (Gen.simd.neon.Neon.detect (α := α)).isSome = true then
      return "neon"
  return "scalar"

@[nospecialize] def Gen.simd.has_lanes {α : Type} [Num α] : Bool :=
  decide ((Gen.simd.batch_path (α := α)) ≠ "scalar")

end ProjModel
