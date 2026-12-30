-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s19
import ProjModel.Gen.iso19111.json_read.s03
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json_read.JsonObject.export_to_json_with {α : Type} [Num α] (self : (Gen.iso19111.json_read.JsonObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String) := do
  match (Gen.iso19111.json.user_object (α := α)) self with
  | .ok object =>
    Gen.iso19111.json.UserObject.export_to_json (α := α) object db format
  | .error axis =>
    if True then
      let mut writer_c := (Gen.iso19111.json.Writer.new (α := α)) format
      let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
      writer_c := t'2
      if ¬ (format.schema.isEmpty = true) then
        let t'4 := Gen.iso19111.json.Writer.key (α := α) writer_c "$schema"
        writer_c := t'4
        let t'6 := Gen.iso19111.json.Writer.string (α := α) writer_c format.schema
        writer_c := t'6
      let t'8 := Gen.iso19111.json.Writer.key (α := α) writer_c "type"
      writer_c := t'8
      let t'10 := Gen.iso19111.json.Writer.string (α := α) writer_c "Axis"
      writer_c := t'10
      let t'12 := Gen.iso19111.json.write_axis_members (α := α) writer_c axis Gen.iso19111.json.Chain.Clear
      writer_c := t'12
      let t'13 ← .ok ()
      let t'15 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
      writer_c := t'15
      return Gen.iso19111.json.Writer.finish (α := α) writer_c
    else
      throw default

@[nospecialize] def Gen.iso19111.json_read.JsonObject.export_to_json {α : Type} [Num α] (self : (Gen.iso19111.json_read.JsonObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.json_read.JsonObject.export_to_json_with (α := α) self db (Gen.iso19111.json.JsonFormat.default' (α := α))

end ProjModel
