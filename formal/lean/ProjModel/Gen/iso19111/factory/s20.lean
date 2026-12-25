-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s19
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.factory.AuthorityObject.export_to_json_with {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 ← (Gen.iso19111.json.user_object_of (α := α)) self
  Gen.iso19111.json.UserObject.export_to_json (α := α) t'1 db format

end ProjModel
