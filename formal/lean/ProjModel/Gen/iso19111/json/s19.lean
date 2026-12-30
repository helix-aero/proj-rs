-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s09
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json.UserObject.export_to_json {α : Type} [Num α] (self : (Gen.iso19111.json.UserObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String) := do
  match self with
  | Gen.iso19111.json.UserObject.Crs crs =>
    Gen.iso19111.model.Crs.export_to_json_with (α := α) crs db format
  | Gen.iso19111.json.UserObject.GeodeticDatum datum =>
    if True then
      let mut writer_c := (Gen.iso19111.json.Writer.new (α := α)) format
      let t'4 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
      writer_c := t'4
      if ¬ (format.schema.isEmpty = true) then
        let t'6 := Gen.iso19111.json.Writer.key (α := α) writer_c "$schema"
        writer_c := t'6
        let t'8 := Gen.iso19111.json.Writer.string (α := α) writer_c format.schema
        writer_c := t'8
      let t'10 ← Gen.iso19111.json.write_datum_fields (α := α) writer_c datum db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum)))
      writer_c := t'10
      let t'12 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
      writer_c := t'12
      return Gen.iso19111.json.Writer.finish (α := α) writer_c
    else
      throw default
  | Gen.iso19111.json.UserObject.ParametricDatum datum =>
    (Gen.iso19111.json.export_plain (α := α)) format ({ type_name := some "ParametricDatum", name := Gen.iso19111.niche.ParametricDatum.name (α := α) datum, calendar := none, origin := none, anchor := Gen.iso19111.niche.ParametricDatum.anchor_definition (α := α) datum, identifiers := Gen.iso19111.niche.ParametricDatum.identifiers (α := α) datum } : Gen.iso19111.json.PlainDatum) db
  | Gen.iso19111.json.UserObject.EngineeringDatum datum =>
    (Gen.iso19111.json.export_plain (α := α)) format ({ type_name := some "EngineeringDatum", name := Gen.iso19111.model.EngineeringDatum.name (α := α) datum, calendar := none, origin := none, anchor := Gen.iso19111.model.EngineeringDatum.anchor_definition (α := α) datum, identifiers := Gen.iso19111.model.EngineeringDatum.identifiers (α := α) datum } : Gen.iso19111.json.PlainDatum) db
  | Gen.iso19111.json.UserObject.TemporalDatum datum =>
    (Gen.iso19111.json.export_plain (α := α)) format ({ type_name := some "TemporalDatum", name := Gen.iso19111.niche.TemporalDatum.name (α := α) datum, calendar := some (Gen.iso19111.niche.TemporalDatum.calendar' (α := α) datum), origin := some (Gen.iso19111.niche.TemporalDatum.temporal_origin (α := α) datum), anchor := none, identifiers := Gen.iso19111.niche.TemporalDatum.identifiers (α := α) datum } : Gen.iso19111.json.PlainDatum) db
  | Gen.iso19111.json.UserObject.VerticalDatum datum =>
    if True then
      let mut writer_c := (Gen.iso19111.json.Writer.new (α := α)) format
      let t'18 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
      writer_c := t'18
      if ¬ (format.schema.isEmpty = true) then
        let t'20 := Gen.iso19111.json.Writer.key (α := α) writer_c "$schema"
        writer_c := t'20
        let t'22 := Gen.iso19111.json.Writer.string (α := α) writer_c format.schema
        writer_c := t'22
      let t'24 ← Gen.iso19111.json.write_vertical_datum_members (α := α) writer_c datum db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) datum)))
      writer_c := t'24
      let t'26 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
      writer_c := t'26
      return Gen.iso19111.json.Writer.finish (α := α) writer_c
    else
      throw default
  | Gen.iso19111.json.UserObject.Ensemble ensemble =>
    if True then
      let mut writer_c := (Gen.iso19111.json.Writer.new (α := α)) format
      let t'29 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
      writer_c := t'29
      if ¬ (format.schema.isEmpty = true) then
        let t'31 := Gen.iso19111.json.Writer.key (α := α) writer_c "$schema"
        writer_c := t'31
        let t'33 := Gen.iso19111.json.Writer.string (α := α) writer_c format.schema
        writer_c := t'33
      let t'35 := Gen.iso19111.json.Writer.key (α := α) writer_c "type"
      writer_c := t'35
      let t'37 := Gen.iso19111.json.Writer.string (α := α) writer_c "DatumEnsemble"
      writer_c := t'37
      let t'39 ← Gen.iso19111.json.write_ensemble_members (α := α) writer_c ensemble db Gen.iso19111.json.Chain.Clear
      writer_c := t'39
      let t'41 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
      writer_c := t'41
      return Gen.iso19111.json.Writer.finish (α := α) writer_c
    else
      throw default
  | Gen.iso19111.json.UserObject.PrimeMeridian meridian =>
    if True then
      let mut writer_c := (Gen.iso19111.json.Writer.new (α := α)) format
      let t'44 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
      writer_c := t'44
      if ¬ (format.schema.isEmpty = true) then
        let t'46 := Gen.iso19111.json.Writer.key (α := α) writer_c "$schema"
        writer_c := t'46
        let t'48 := Gen.iso19111.json.Writer.string (α := α) writer_c format.schema
        writer_c := t'48
      let t'50 := Gen.iso19111.json.Writer.key (α := α) writer_c "type"
      writer_c := t'50
      let t'52 := Gen.iso19111.json.Writer.string (α := α) writer_c "PrimeMeridian"
      writer_c := t'52
      let t'54 := Gen.iso19111.json.write_meridian_members (α := α) writer_c meridian db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.PrimeMeridian.identifiers (α := α) meridian)))
      writer_c := t'54
      let t'55 ← .ok ()
      let t'57 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
      writer_c := t'57
      return Gen.iso19111.json.Writer.finish (α := α) writer_c
    else
      throw default
  | Gen.iso19111.json.UserObject.Ellipsoid ellipsoid =>
    return Gen.iso19111.model.Ellipsoid.export_to_json (α := α) ellipsoid db format
  | Gen.iso19111.json.UserObject.Operation operation =>
    Gen.iso19111.model.CoordinateOperation.export_to_json_with (α := α) operation db format
  | Gen.iso19111.json.UserObject.CoordinateMetadata metadata =>
    if True then
      let mut writer_c := (Gen.iso19111.json.Writer.new (α := α)) format
      let t'62 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
      writer_c := t'62
      if ¬ (format.schema.isEmpty = true) then
        let t'64 := Gen.iso19111.json.Writer.key (α := α) writer_c "$schema"
        writer_c := t'64
        let t'66 := Gen.iso19111.json.Writer.string (α := α) writer_c format.schema
        writer_c := t'66
      let t'68 := Gen.iso19111.json.Writer.key (α := α) writer_c "type"
      writer_c := t'68
      let t'70 := Gen.iso19111.json.Writer.string (α := α) writer_c "CoordinateMetadata"
      writer_c := t'70
      let t'72 := Gen.iso19111.json.Writer.key (α := α) writer_c "crs"
      writer_c := t'72
      let t'74 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
      writer_c := t'74
      let crs := Gen.iso19111.coordinate_metadata.CoordinateMetadata.crs' (α := α) metadata
      let place := (Gen.iso19111.json.Place.inside (α := α)) Gen.iso19111.json.Chain.Clear ((Gen.iso19111.json.crs_ident (α := α)) crs) Gen.iso19111.json.Allow.Asked
      let t'76 ← Gen.iso19111.json.write_crs (α := α) writer_c crs db place
      writer_c := t'76
      let t'78 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
      writer_c := t'78
      match Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch (α := α) metadata with
      | some epoch =>
        let t'81 := Gen.iso19111.json.Writer.key (α := α) writer_c "coordinateEpoch"
        writer_c := t'81
        let t'83 := Gen.iso19111.json.Writer.number (α := α) writer_c epoch
        writer_c := t'83
      | _ =>
        pure ()
      let t'85 ← .ok ()
      let t'87 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
      writer_c := t'87
      return Gen.iso19111.json.Writer.finish (α := α) writer_c
    else
      throw default

end ProjModel
