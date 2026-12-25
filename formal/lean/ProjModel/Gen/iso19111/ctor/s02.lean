-- Written by formal/extract from src/iso19111/ctor.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.ctor.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.ctor.identify {α : Type} [Num α] (stored : (Array (Gen.iso19111.model.Parameter α))) (method : (Gen.iso19111.model.OperationMethod α)) (specs : (Array (Gen.iso19111.ctor.ParameterSpec α))) (method_space : String) (method_code : String) : ((Array (Gen.iso19111.model.Parameter α)) × (Gen.iso19111.model.OperationMethod α)) := Id.run do
  let mut stored := stored
  let mut method := method
  method := ({ method with code_space := method_space } : (Gen.iso19111.model.OperationMethod α))
  method := ({ method with code := method_code } : (Gen.iso19111.model.OperationMethod α))
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat stored.size) (Int.ofNat specs.size)) do
    let t'5 := t'2
    let spec := Rs.idx specs t'2
    stored := Rs.setIdx stored t'5 ({ (Rs.idx stored t'5) with code_space := spec.code_space } : (Gen.iso19111.model.Parameter α))
    stored := Rs.setIdx stored t'5 ({ (Rs.idx stored t'5) with code := spec.code } : (Gen.iso19111.model.Parameter α))
  return (stored, method)

@[nospecialize] def Gen.iso19111.ctor.method_epsg_code {α : Type} [Num α] (name : String) : (Option Int) :=
  (Option.map (fun (method : Gen.iso19111.parammap.MethodMap) => method.epsg_code) ((Gen.iso19111.parammap.method_by_name (α := α)) name)).filter (fun (code : Int) => decide (code ≠ (0 : Int)))

@[nospecialize] def Gen.iso19111.ctor.parameters_of {α : Type} [Num α] (specs : (Array (Gen.iso19111.ctor.ParameterSpec α))) : ((Array (Gen.iso19111.model.OperationParameter α)) × (Array (Gen.iso19111.model.ParameterValue α))) :=
  (let parameters := specs.map (fun (spec : (Gen.iso19111.ctor.ParameterSpec α)) => (Gen.iso19111.model.OperationParameter.create (α := α)) spec.name); let values := specs.map (fun (spec : (Gen.iso19111.ctor.ParameterSpec α)) => spec.value); (parameters, values))

end ProjModel
