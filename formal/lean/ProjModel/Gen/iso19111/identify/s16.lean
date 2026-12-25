-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.identify.identify_by_code {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (factory : (Gen.iso19111.factory.AuthorityFactory α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (order : Gen.iso19111.equiv.IdentifyAxisOrder) : (Option ((Gen.iso19111.model.Crs α) × Int)) := Id.run do
  for identifier in Gen.iso19111.model.GeodeticCRS.identifiers (α := α) crs do
    if ¬ (((Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory).isEmpty = true) ∨ ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = (Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory))) then
      continue
    let looked := Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
    match looked with
    | .ok found =>
      let confidence := if ((Gen.iso19111.identify.db_equivalent (α := α)) crs found order db) = true then (100 : Int) else (25 : Int)
      return some ((Gen.iso19111.identify.to_crs (α := α)) found, confidence)
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.iso19111.identify.search_by_datum_code {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (factory : (Gen.iso19111.factory.AuthorityFactory α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (order : Gen.iso19111.equiv.IdentifyAxisOrder) (crs_type : String) (hits : (Array (Gen.iso19111.identify.Hit α))) : (Bool × (Array (Gen.iso19111.identify.Hit α))) := Id.run do
  let mut hits := hits
  let mut modified := false
  for identifier in Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum do
    let .ok found := Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum (α := α) factory (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier) crs_type
      | continue
    for candidate in found do
      if ((Gen.iso19111.identify.db_equivalent (α := α)) crs candidate order db) = true then
        hits := hits.push ({ crs := candidate, confidence := (70 : Int) } : (Gen.iso19111.identify.Hit α))
        modified := true
  return (modified, hits)

@[nospecialize] def Gen.iso19111.identify.identify_proj_string {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option String) := do
  let mut t'1 : String := default
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transf =>
    let t'3 ← (Gen.iso19111.model.Transformation.export_to_proj_string (α := α) transf Gen.iso19111.pipeline.ProjLines.Single).toOption
    t'1 := t'3
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let t'5 ← (Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string (α := α) concatenated Gen.iso19111.pipeline.ProjLines.Single).toOption
    t'1 := t'5
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    return (← none)
  let text := t'1
  some (Rs.replace text (Rs.pStr " +rx=0 +ry=0 +rz=0 +s=0 +convention=position_vector") "")

end ProjModel
