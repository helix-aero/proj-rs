-- Written by formal/extract from src/simd/kernels.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.kernels.DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

@[nospecialize] def Gen.simd.kernels.RAD_TO_DEG {α : Type} [Num α] : α :=
  (180.0 : α) / (Num.pi : α)

@[nospecialize] def Gen.simd.kernels.ASIN_LIMIT {α : Type} [Num α] : α :=
  (0.97 : α)

end ProjModel
