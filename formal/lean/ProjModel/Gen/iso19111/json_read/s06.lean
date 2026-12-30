-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.json_read.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json_read.Reader.build_conversion {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "method"
  let method := t'1
  let t'2 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let mut identified := t'2
  let t'3 ← Gen.iso19111.json_read.Reader.properties (α := α) self method false
  let mut method_properties := t'3
  let inverse := (Rs.startsWith identified.name (Rs.pStr "Inverse of ")) && (Rs.startsWith method_properties.name (Rs.pStr "Inverse of "))
  if inverse = true then
    let t'5 := Gen.iso19111.json_read.remove_inverse_of (α := α) identified
    identified := t'5
    let t'7 := Gen.iso19111.json_read.remove_inverse_of (α := α) method_properties
    method_properties := t'7
  let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO method_properties.identifiers 0)).getD default
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  if ((Gen.iso19111.json_read.contains (α := α)) object "parameters") = true then
    let t'8 ← (Gen.iso19111.json_read.get_array (α := α)) object "parameters"
    for parameter in t'8 do
      let Gen.crs_text.Value.Object parameter'9 := parameter
        | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"parameters\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α))))
      let t'11 ← Gen.iso19111.json_read.Reader.build_parameter (α := α) self parameter'9
      parameters := parameters.push t'11
  let mut conversion := (Gen.iso19111.model.Conversion.create_with_method (α := α)) method_properties.name code_space code parameters
  conversion := ({ conversion with identified := identified } : (Gen.iso19111.model.Conversion α))
  return if inverse = true then (Gen.iso19111.model.Conversion.inverse (α := α) conversion) else conversion

end ProjModel
