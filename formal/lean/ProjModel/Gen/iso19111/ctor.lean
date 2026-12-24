-- Written by formal/extract from src/iso19111/ctor.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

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

def Gen.iso19111.ctor.parameters_of {α : Type} [Num α] (specs : (Array (Gen.iso19111.ctor.ParameterSpec α))) : ((Array (Gen.iso19111.model.OperationParameter α)) × (Array (Gen.iso19111.model.ParameterValue α))) :=
  (let parameters := specs.map (fun (spec : (Gen.iso19111.ctor.ParameterSpec α)) => (Gen.iso19111.model.OperationParameter.create (α := α)) spec.name); let values := specs.map (fun (spec : (Gen.iso19111.ctor.ParameterSpec α)) => spec.value); (parameters, values))

end ProjModel
