-- Written by formal/extract from src/simd/neon.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.neon.MANTISSA_BITS {α : Type} [Num α] : Int :=
  (4503599627370495 : Int)

@[nospecialize] def Gen.simd.neon.ONE_BITS {α : Type} [Num α] : Int :=
  (4607182418800017408 : Int)

@[nospecialize] def Gen.simd.neon.SIGN_BIT {α : Type} [Num α] : Int :=
  (9223372036854775808 : Int)

end ProjModel
