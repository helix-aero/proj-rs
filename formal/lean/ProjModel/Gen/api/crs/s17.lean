-- Written by formal/extract from src/api/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.context.s03
import ProjModel.Gen.api.crs.s04
import ProjModel.Gen.api.error
import ProjModel.Gen.context.s16
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.network.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.api.crs.Crs.from_user_input {α : Type} [Num α] (context : (Gen.api.context.Context α)) (input : String) : (Except Gen.api.error.Error (Gen.api.crs.Crs α)) := do
  if (Rs.trim input).isEmpty = true then
    throw (Gen.api.error.Error.InvalidInput "the CRS text is empty")
  if (Rs.contains input (Rs.pChar '\x00')) = true then
    throw (Gen.api.error.Error.InvalidInput "the CRS text contains a nul byte")
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.Crs ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) ((Gen.network.with_context (α := α)) context.net (fun (_ : Unit) => Gen.context.Context.create_from_user_input (α := α) context.legacy input) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)))
  let object := t'1
  return ({ object := object, context := context } : (Gen.api.crs.Crs α))

end ProjModel
