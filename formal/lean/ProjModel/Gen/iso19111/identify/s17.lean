-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s01
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.identify.s16
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.identify.search_by_ellipsoid {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (factory : (Gen.iso19111.factory.AuthorityFactory α)) (u_db : (Gen.iso19111.factory.DatabaseContext α)) (order : Gen.iso19111.equiv.IdentifyAxisOrder) (crs_type : String) (hits : (Array (Gen.iso19111.identify.Hit α))) : (Array (Gen.iso19111.identify.Hit α)) := Id.run do
  let mut hits := hits
  let ellipsoids : (Array (Gen.iso19111.model.Ellipsoid α)) := if (Gen.iso19111.model.Ellipsoid.identifiers (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame)).isEmpty = true then ((Gen.iso19111.factory.AuthorityFactory.create_ellipsoid_from_existing (α := α) factory (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame)).toOption.getD default) else #[Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame]
  let this_axes := (Gen.iso19111.identify.axis_list (α := α)) crs
  for ellipsoid in ellipsoids do
    for identifier in Gen.iso19111.model.Ellipsoid.identifiers (α := α) ellipsoid do
      let .ok found := Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_ellipsoid (α := α) factory (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier) crs_type
        | continue
      for candidate in found do
        let some candidate_frame := (Gen.iso19111.identify.owning_frame (α := α)) candidate
          | continue
        let ellipsoid_matches := (Gen.iso19111.equiv.ellipsoid_parameters_match (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) candidate_frame) ellipsoid
        let meridian_matches := (Gen.iso19111.equiv.meridian_equivalent (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) candidate_frame) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame)
        let axes_match := (decide (order = Gen.iso19111.equiv.IdentifyAxisOrder.Implicit)) || ((Gen.iso19111.equiv.directions_and_units (α := α)) this_axes ((Gen.iso19111.identify.axis_list (α := α)) candidate))
        if ((ellipsoid_matches = true) ∧ (meridian_matches = true)) ∧ (axes_match = true) then
          hits := hits.push ({ crs := candidate, confidence := (60 : Int) } : (Gen.iso19111.identify.Hit α))
  return hits

@[nospecialize] def Gen.iso19111.identify.search_by_datum_or_ellipsoid {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (factory : (Gen.iso19111.factory.AuthorityFactory α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (order : Gen.iso19111.equiv.IdentifyAxisOrder) (crs_type : String) (hits : (Array (Gen.iso19111.identify.Hit α))) : (Array (Gen.iso19111.identify.Hit α)) := Id.run do
  let mut hits := hits
  let some frame := (Gen.iso19111.identify.owning_frame (α := α)) crs
    | return hits
  if ¬ ((Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame).isEmpty = true) then
    let (t'1, t'2) := Gen.iso19111.identify.search_by_datum_code (α := α) crs frame factory db order crs_type hits
    hits := t'2
    return hits
  let mut modified := false
  match Gen.iso19111.factory.AuthorityFactory.create_geodetic_datums_by_name (α := α) factory (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) with
  | .ok datums =>
    for datum in datums do
      let (t'3, t'4) := Gen.iso19111.identify.search_by_datum_code (α := α) crs datum factory db order crs_type hits
      hits := t'4
      if t'3 = true then
        modified := true
  | _ =>
    pure ()
  if ¬ (modified = true) then
    let t'6 := Gen.iso19111.identify.search_by_ellipsoid (α := α) crs frame factory db order crs_type hits
    hits := t'6
  return hits

end ProjModel
