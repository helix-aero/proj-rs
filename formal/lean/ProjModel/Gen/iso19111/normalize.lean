-- Written by formal/extract from src/iso19111/normalize.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.normalize

def AXIS_ORDER_CHANGE_2D {α : Type} [Num α] : String :=
  "15498"

def AXIS_ORDER_CHANGE_2D_NAME {α : Type} [Num α] : String :=
  "axis order change (2D)"

def AXIS_ORDER_REVERSAL_2D {α : Type} [Num α] : Int :=
  (9843 : Int)

def NORMALIZED_SUFFIX {α : Type} [Num α] : String :=
  " (with axis order normalized for visualization)"

end Gen.iso19111.normalize

end ProjModel
