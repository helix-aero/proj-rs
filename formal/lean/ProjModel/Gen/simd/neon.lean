-- Written by formal/extract from src/simd/neon.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.simd.neon

def MANTISSA_BITS {α : Type} [Num α] : Int :=
  (4503599627370495 : Int)

def ONE_BITS {α : Type} [Num α] : Int :=
  (4607182418800017408 : Int)

def SIGN_BIT {α : Type} [Num α] : Int :=
  (9223372036854775808 : Int)

end Gen.simd.neon

end ProjModel
