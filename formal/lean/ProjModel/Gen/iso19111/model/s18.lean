-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.identify.s00
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.identify.s16
import ProjModel.Gen.iso19111.identify.s17
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s17
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.identify_with {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) := Id.run do
  let some factory'1 := factory
    | return Gen.iso19111.model.GeodeticCRS.identify (α := α) self
  let db := Gen.iso19111.factory.AuthorityFactory.database_context (α := α) factory'1
  let order := (Gen.iso19111.identify.axis_order (α := α)) self
  let mut hits : (Array (Gen.iso19111.identify.Hit α)) := #[]
  if ((Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1).isEmpty = true) ∨ ((Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1) = "EPSG") then
    match (Gen.iso19111.identify.hardcoded_match (α := α)) self order db with
    | some found =>
      return #[found]
    | _ =>
      pure ()
  let crs_type := (Gen.iso19111.identify.geodetic_type (α := α)) self
  let name := Gen.iso19111.model.GeodeticCRS.name (α := α) self
  if ((Gen.iso19111.identify.insignificant (α := α)) name) = true then
    let t'4 := Gen.iso19111.identify.search_by_datum_or_ellipsoid (α := α) self factory'1 db order crs_type hits
    hits := t'4
  else
    if ((Gen.iso19111.identify.compatible_authority (α := α)) (Gen.iso19111.model.GeodeticCRS.identifiers (α := α) self) factory'1) = true then
      match (Gen.iso19111.identify.identify_by_code (α := α)) self factory'1 db order with
      | some found =>
        return #[found]
      | _ =>
        pure ()
    else
      let mut above_25 := false
      for mode in #[Gen.iso19111.factory.NameMatch.Exact, Gen.iso19111.factory.NameMatch.Approximate] do
        let .ok objects := Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_by_name (α := α) factory'1 name mode
          | break
        for crs in objects do
          if ((Gen.iso19111.identify.db_equivalent (α := α)) self crs order db) = true then
            if (Gen.iso19111.model.GeodeticCRS.name (α := α) crs) = name then
              return #[((Gen.iso19111.identify.to_crs (α := α)) crs, (100 : Int))]
            let confidence := if ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name (Gen.iso19111.model.GeodeticCRS.name (α := α) crs)) = true then (90 : Int) else (70 : Int)
            hits := hits.push ({ crs := crs, confidence := confidence } : (Gen.iso19111.identify.Hit α))
            above_25 := true
          else
            hits := hits.push ({ crs := crs, confidence := (25 : Int) } : (Gen.iso19111.identify.Hit α))
        if ¬ (hits.isEmpty = true) then
          break
      if ¬ (above_25 = true) then
        let t'6 := Gen.iso19111.identify.search_by_datum_or_ellipsoid (α := α) self factory'1 db order crs_type hits
        hits := t'6
  let t'8 := Gen.iso19111.identify.sort_hits (α := α) self db hits
  hits := t'8
  if ((Int.ofNat hits.size) ≥ (2 : Int)) ∧ ((Rs.idx hits (0 : Int)).confidence = (90 : Int)) then
    let mut kept : (Array (Gen.iso19111.identify.Hit α)) := #[]
    for hit in hits do
      if hit.confidence = (90 : Int) then
        kept := kept.push hit
      else
        break
    hits := kept
  return hits.map (fun (hit : (Gen.iso19111.identify.Hit α)) => ((Gen.iso19111.identify.to_crs (α := α)) hit.crs, hit.confidence))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.identify_with {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  Gen.iso19111.model.GeodeticCRS.identify_with (α := α) (Gen.iso19111.model.GeodeticCRS.Geographic self) factory

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.export_to_json_with {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut writer := (Gen.iso19111.json.Writer.new (α := α)) format
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  if ¬ (format.schema.isEmpty = true) then
    let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "$schema"
    writer := t'4
    let t'6 := Gen.iso19111.json.Writer.string (α := α) writer format.schema
    writer := t'6
  let t'8 ← Gen.iso19111.json.write_operation (α := α) writer self db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.operation_ident (α := α)) self))
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'10
  return Gen.iso19111.json.Writer.finish (α := α) writer

end ProjModel
