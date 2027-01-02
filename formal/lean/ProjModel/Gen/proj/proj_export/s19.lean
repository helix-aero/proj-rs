-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.proj.proj_export.s02
import ProjModel.Gen.proj.proj_export.s16
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.proj_export.to_projjson {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (multiline : (Option Bool)) (indentation_width : (Option Int)) (schema : (Option String)) : (Except Gen.proj.ProjError String) := do
  let t'1 ← Rs.okOr ((Gen.proj.proj_export.exportable_of (α := α)) proj) Gen.proj.ProjError.ExportToJson
  let (object, db) := t'1
  let mut format := (Gen.iso19111.json.JsonFormat.with_lines (α := α)) (match multiline with | some false => Gen.iso19111.json.JsonLines.Single | none | some true => Gen.iso19111.json.JsonLines.Multi)
  match indentation_width with
  | some width =>
    format := Gen.iso19111.json.JsonFormat.with_indent_width (α := α) format width
  | _ =>
    pure ()
  match schema with
  | some schema'4 =>
    format := Gen.iso19111.json.JsonFormat.with_schema (α := α) format schema'4
  | _ =>
    pure ()
  Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.ExportToJson) (match object with | Gen.proj.proj_export.Exportable.Crs crs => Gen.iso19111.model.Crs.export_to_json_with (α := α) crs db format | Gen.proj.proj_export.Exportable.Operation operation => Gen.iso19111.model.CoordinateOperation.export_to_json_with (α := α) operation db format)

end ProjModel
