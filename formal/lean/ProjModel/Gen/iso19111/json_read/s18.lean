-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s09
import ProjModel.Gen.iso19111.json.s17
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json_read.JsonObject.export_to_json_with {α : Type} [Num α] (self : (Gen.iso19111.json_read.JsonObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String) := do
  match self with
  | Gen.iso19111.json_read.JsonObject.Crs crs =>
    return (← Gen.iso19111.model.Crs.export_to_json_with (α := α) crs db format)
  | _ =>
    pure ()
  let mut writer := (Gen.iso19111.json.Writer.new (α := α)) format
  let t'4 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'4
  if ¬ (format.schema.isEmpty = true) then
    let t'6 := Gen.iso19111.json.Writer.key (α := α) writer "$schema"
    writer := t'6
    let t'8 := Gen.iso19111.json.Writer.string (α := α) writer format.schema
    writer := t'8
  match self with
  | Gen.iso19111.json_read.JsonObject.Ellipsoid ellipsoid =>
    let t'11 := Gen.iso19111.json.Writer.key (α := α) writer "type"
    writer := t'11
    let t'13 := Gen.iso19111.json.Writer.string (α := α) writer "Ellipsoid"
    writer := t'13
    let t'15 := Gen.iso19111.json.write_ellipsoid_members (α := α) writer ellipsoid db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.Ellipsoid.identifiers (α := α) ellipsoid)))
    writer := t'15
  | Gen.iso19111.json_read.JsonObject.PrimeMeridian meridian =>
    let t'18 := Gen.iso19111.json.Writer.key (α := α) writer "type"
    writer := t'18
    let t'20 := Gen.iso19111.json.Writer.string (α := α) writer "PrimeMeridian"
    writer := t'20
    let t'22 := Gen.iso19111.json.write_meridian_members (α := α) writer meridian db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.PrimeMeridian.identifiers (α := α) meridian)))
    writer := t'22
  | Gen.iso19111.json_read.JsonObject.Axis axis =>
    let t'25 := Gen.iso19111.json.Writer.key (α := α) writer "type"
    writer := t'25
    let t'27 := Gen.iso19111.json.Writer.string (α := α) writer "Axis"
    writer := t'27
    let t'29 := Gen.iso19111.json.write_axis_members (α := α) writer axis Gen.iso19111.json.Chain.Clear
    writer := t'29
  | Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame datum =>
    let t'32 ← Gen.iso19111.json.write_datum_fields (α := α) writer datum db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum)))
    writer := t'32
  | Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame datum =>
    let t'35 ← Gen.iso19111.json.write_vertical_datum_members (α := α) writer datum db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) datum)))
    writer := t'35
  | Gen.iso19111.json_read.JsonObject.DatumEnsemble ensemble =>
    let t'38 := Gen.iso19111.json.Writer.key (α := α) writer "type"
    writer := t'38
    let t'40 := Gen.iso19111.json.Writer.string (α := α) writer "DatumEnsemble"
    writer := t'40
    let t'42 ← Gen.iso19111.json.write_ensemble_members (α := α) writer ensemble db
    writer := t'42
  | Gen.iso19111.json_read.JsonObject.Transformation transformation =>
    let t'45 ← Gen.iso19111.json.write_transformation (α := α) writer transformation db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.Transformation.identifiers (α := α) transformation)))
    writer := t'45
  | Gen.iso19111.json_read.JsonObject.Concatenated operation =>
    let t'48 ← Gen.iso19111.json.write_concatenated (α := α) writer operation db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) operation.identified.identifiers))
    writer := t'48
  | Gen.iso19111.json_read.JsonObject.Conversion _ | Gen.iso19111.json_read.JsonObject.Crs _ =>
    throw (Gen.iso19111.model.FactoryError.Format "PROJJSON export of this object is not built")
  let t'51 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'51
  return Gen.iso19111.json.Writer.finish (α := α) writer

@[nospecialize] def Gen.iso19111.json_read.JsonObject.export_to_json {α : Type} [Num α] (self : (Gen.iso19111.json_read.JsonObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.json_read.JsonObject.export_to_json_with (α := α) self db (Gen.iso19111.json.JsonFormat.default' (α := α))

end ProjModel
