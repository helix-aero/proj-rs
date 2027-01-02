-- Written by formal/extract from src/iso19111/normalize.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.normalize.NORMALIZED_SUFFIX {α : Type} [Num α] : String :=
  " (with axis order normalized for visualization)"

@[nospecialize] def Gen.iso19111.normalize.AXIS_ORDER_CHANGE_2D {α : Type} [Num α] : String :=
  "15498"

@[nospecialize] def Gen.iso19111.normalize.AXIS_ORDER_CHANGE_2D_NAME {α : Type} [Num α] : String :=
  "axis order change (2D)"

@[nospecialize] def Gen.iso19111.normalize.AXIS_ORDER_REVERSAL_2D {α : Type} [Num α] : Int :=
  (9843 : Int)

end ProjModel
