-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.normalize.s12
import ProjModel.Gen.proj.proj_export.s00
import ProjModel.Gen.proj.proj_export.s02
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj_iso.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.proj.proj_export.exportable_of {α : Type} [Num α] (proj : (Gen.proj.Proj α)) : (Option ((Gen.proj.proj_export.Exportable α) × (Gen.iso19111.factory.DatabaseContext α))) := do
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.create (α := α)).toOption
  let db := t'1
  let t'2 := proj.body
  match t'2 with
  | Gen.proj.Body.Single =>
    pure ()
  | Gen.proj.Body.Native _ =>
    if (((Gen.proj.proj_export.has_crs_token (α := α)) proj.definition) = true) then
      pure ()
    else
      match t'2 with
      | Gen.proj.Body.Iso pipeline =>
        let t'6 ← (Gen.iso19111.normalize.normalize_for_visualization (α := α)) (Gen.proj_iso.IsoPipeline.chosen' (α := α) pipeline)
        let normalized := t'6
        return (← some (Gen.proj.proj_export.Exportable.Operation normalized, db))
      | Gen.proj.Body.Native _ =>
        return (← none)
      | _ =>
        return default
  | _ =>
    match t'2 with
    | Gen.proj.Body.Iso pipeline =>
      let t'9 ← (Gen.iso19111.normalize.normalize_for_visualization (α := α)) (Gen.proj_iso.IsoPipeline.chosen' (α := α) pipeline)
      let normalized := t'9
      return (← some (Gen.proj.proj_export.Exportable.Operation normalized, db))
    | Gen.proj.Body.Native _ =>
      return (← none)
    | _ =>
      return default
  let t'11 ← ((Gen.iso19111.json.create_from_user_input (α := α)) proj.definition db).toOption
  let crs := t'11
  some (Gen.proj.proj_export.Exportable.Crs crs, db)

def Gen.proj.proj_export.to_projjson {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (multiline : (Option Bool)) (indentation_width : (Option Int)) (schema : (Option String)) : (Except Gen.proj.ProjError String) := do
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
