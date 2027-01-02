-- Written by formal/extract from src/iso19111/ctor.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.ctor.ParameterSpec (α : Type) where
  name : String
  code_space : String
  code : String
  value : (Gen.iso19111.model.ParameterValue α)
deriving Inhabited

end ProjModel
