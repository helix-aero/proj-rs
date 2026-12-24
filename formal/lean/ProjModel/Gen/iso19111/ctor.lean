-- Written by formal/extract from src/iso19111/ctor.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.ctor

structure ParameterSpec (α : Type) where
  name : String
  code_space : String
  code : String
  value : (Gen.iso19111.model.ParameterValue α)
deriving Inhabited

end Gen.iso19111.ctor

end ProjModel
