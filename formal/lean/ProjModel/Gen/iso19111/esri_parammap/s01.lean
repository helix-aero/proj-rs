-- Written by formal/extract from src/iso19111/esri_parammap.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.esri_parammap.equivalent_text {α : Type} [Num α] (present : (Array (String × String))) (esri_name : String) : (Option String) :=
  Option.map (fun ((_, value) : (String × String)) => value) (present.find? (fun ((name, _) : (String × String)) => (Gen.iso19111.equiv.are_equivalent_parameters (α := α)) name esri_name))

@[nospecialize] def Gen.iso19111.esri_parammap.parse_esri_number {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError α) :=
  Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("unhandled parameter value type : " ++ text)) (Rs.parseF (Rs.trim text) : Except Unit α)

end ProjModel
