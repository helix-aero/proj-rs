-- Written by formal/extract from src/proj/convert_iter.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.proj.convert_iter

def BLOCK {α : Type} [Num α] : Int :=
  (1024 : Int)

end Gen.proj.convert_iter

end ProjModel
