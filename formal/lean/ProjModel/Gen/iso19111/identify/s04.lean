-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s01
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.identify.s00
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.identify.alias_from_identifier {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (this_name : String) (other_name : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool := Id.run do
  let some identifier := Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame) 0
    | return false
  let official := Gen.iso19111.factory.DatabaseContext.object_name (α := α) db "geodetic_datum" (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
  let aliases := Gen.iso19111.factory.DatabaseContext.get_aliases (α := α) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier) this_name "geodetic_datum" ""
  let matches' := fun (name : String) => ((!official.isEmpty) && ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name official)) || (aliases.any (fun (alias : String) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name alias))
  return (matches' this_name) && (matches' other_name)

@[nospecialize] def Gen.iso19111.identify.alias_from_name {α : Type} [Num α] (this_name : String) (other_name : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  (Gen.iso19111.factory.DatabaseContext.get_aliases (α := α) db "" "" this_name "geodetic_datum" "").any (fun (alias : String) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) other_name alias)

@[nospecialize] def Gen.iso19111.identify.names_alias {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) (left_name : String) (right : (Gen.iso19111.model.GeodeticReferenceFrame α)) (right_name : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool := Id.run do
  if ((left_name = right_name) ∨ (left_name = "unknown")) ∨ (right_name = "unknown") then
    return true
  if (((Gen.iso19111.identify.starts_unknown_based (α := α)) left_name) = true) ∨ (((Gen.iso19111.identify.starts_unknown_based (α := α)) right_name) = true) then
    return false
  if (¬ ((Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) left).isEmpty = true)) ∧ (((Gen.iso19111.identify.alias_from_identifier (α := α)) left left_name right_name db) = true) then
    return true
  if (¬ ((Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) right).isEmpty = true)) ∧ (((Gen.iso19111.identify.alias_from_identifier (α := α)) right right_name left_name db) = true) then
    return true
  return ((Gen.iso19111.identify.alias_from_name (α := α)) left_name right_name db) || ((Gen.iso19111.identify.alias_from_name (α := α)) right_name left_name db)

@[nospecialize] def Gen.iso19111.identify.datum_names_match {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) (right : (Gen.iso19111.model.GeodeticReferenceFrame α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool := Id.run do
  let left_prefixed := (Gen.iso19111.identify.has_d_prefix (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left)
  let right_prefixed := (Gen.iso19111.identify.has_d_prefix (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right)
  if (left_prefixed = true) ∧ (¬ (right_prefixed = true)) then
    let stripped := Rs.sliceStr (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) (2 : Int) (Rs.slen (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left))
    return ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) stripped (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right)) || ((Gen.iso19111.identify.names_alias (α := α)) left stripped right (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right) db)
  if (right_prefixed = true) ∧ (¬ (left_prefixed = true)) then
    let stripped := Rs.sliceStr (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right) (2 : Int) (Rs.slen (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right))
    return ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) stripped) || ((Gen.iso19111.identify.names_alias (α := α)) left (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) right stripped db)
  return (Gen.iso19111.identify.names_alias (α := α)) left (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) right (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right) db

@[nospecialize] def Gen.iso19111.identify.frames_match {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) (right : (Gen.iso19111.model.GeodeticReferenceFrame α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  (((((Gen.iso19111.identify.datum_names_match (α := α)) left right db) && ((Gen.iso19111.equiv.same_epoch (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) right))) && ((Gen.iso19111.equiv.models_equivalent (α := α)) ((Gen.iso19111.equiv.geodetic_motion (α := α)) left) ((Gen.iso19111.equiv.geodetic_motion (α := α)) right))) && ((Gen.iso19111.equiv.ellipsoid_parameters_match (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) right))) && ((Gen.iso19111.equiv.meridian_equivalent (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) right))

@[nospecialize] def Gen.iso19111.identify.db_equivalent {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (candidate : (Gen.iso19111.model.GeodeticCRS α)) (order : Gen.iso19111.equiv.IdentifyAxisOrder) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool := Id.run do
  let (some left, some right) := ((Gen.iso19111.identify.owning_frame (α := α)) crs, (Gen.iso19111.identify.owning_frame (α := α)) candidate)
    | return false
  if ¬ (((Gen.iso19111.identify.frames_match (α := α)) left right db) = true) then
    return false
  if ((Gen.iso19111.equiv.geodetic_extensions_compatible (α := α)) crs candidate) = true then
    return (Gen.iso19111.equiv.identify_axes_match (α := α)) crs candidate order
  return (decide (order = Gen.iso19111.equiv.IdentifyAxisOrder.Implicit)) && ((Gen.iso19111.equiv.identify_axes_swapped (α := α)) crs candidate)

@[nospecialize] def Gen.iso19111.identify.compatible_authority {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) (factory : (Gen.iso19111.factory.AuthorityFactory α)) : Bool := Id.run do
  if identifiers.isEmpty = true then
    return false
  return (Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory).isEmpty || (identifiers.any (fun (identifier : Gen.iso19111.model.Identifier) => decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = (Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory))))

@[nospecialize] def Gen.iso19111.identify.hardcoded_match {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (order : Gen.iso19111.equiv.IdentifyAxisOrder) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option ((Gen.iso19111.model.Crs α) × Int)) := Id.run do
  let candidates := #[Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α)), Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4267 (α := α)), Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4269 (α := α))]
  for candidate in candidates do
    let name_equal := decide ((Gen.iso19111.model.GeodeticCRS.name (α := α) crs) = (Gen.iso19111.model.GeodeticCRS.name (α := α) candidate))
    let equivalent := (Gen.iso19111.identify.db_equivalent (α := α)) crs candidate order db
    if ((((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) (Gen.iso19111.model.GeodeticCRS.name (α := α) crs) (Gen.iso19111.model.GeodeticCRS.name (α := α) candidate)) = true) ∧ (equivalent = true)) ∧ (name_equal = true) then
      return some ((Gen.iso19111.identify.to_crs (α := α)) candidate, (100 : Int))
  return none

@[nospecialize] def Gen.iso19111.identify.frame_matches {α : Type} [Num α] (frame : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (candidate : (Gen.iso19111.model.GeodeticCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  match (frame, (Gen.iso19111.identify.owning_frame (α := α)) candidate) with | (some frame'1, some other) => (Gen.iso19111.identify.frames_match (α := α)) frame'1 other db | _ => false

@[nospecialize] def Gen.iso19111.identify.sort_hits {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (hits : (Array (Gen.iso19111.identify.Hit α))) : (Array (Gen.iso19111.identify.Hit α)) := Id.run do
  let mut hits := hits
  let frame := (Gen.iso19111.identify.owning_frame (α := α)) crs
  let axes := (Gen.iso19111.identify.axis_list (α := α)) crs
  let name := Gen.iso19111.model.GeodeticCRS.name (α := α) crs
  hits := Rs.sortBy (fun (left : (Gen.iso19111.identify.Hit α)) (right : (Gen.iso19111.identify.Hit α)) => Ordering.then (Ordering.then (Ordering.then (Ordering.then (Ordering.then (Ordering.then (Rs.cmpI right.confidence left.confidence) ((Gen.iso19111.identify.prefer (α := α)) (decide ((Gen.iso19111.model.GeodeticCRS.name (α := α) left.crs) = name)) (decide ((Gen.iso19111.model.GeodeticCRS.name (α := α) right.crs) = name)))) ((Gen.iso19111.identify.prefer (α := α)) ((Gen.iso19111.identify.frame_matches (α := α)) frame left.crs db) ((Gen.iso19111.identify.frame_matches (α := α)) frame right.crs db))) ((Gen.iso19111.identify.prefer (α := α)) ((Gen.iso19111.equiv.directions_and_units (α := α)) axes ((Gen.iso19111.identify.axis_list (α := α)) left.crs)) ((Gen.iso19111.equiv.directions_and_units (α := α)) axes ((Gen.iso19111.identify.axis_list (α := α)) right.crs)))) ((Gen.iso19111.identify.prefer (α := α)) (decide ((Int.ofNat ((Gen.iso19111.identify.axis_list (α := α)) left.crs).size) = (Int.ofNat axes.size))) (decide ((Int.ofNat ((Gen.iso19111.identify.axis_list (α := α)) right.crs).size) = (Int.ofNat axes.size))))) ((Gen.iso19111.identify.prefer (α := α)) ((Gen.iso19111.identify.ellipsoid_name_is_crs_name (α := α)) left.crs) ((Gen.iso19111.identify.ellipsoid_name_is_crs_name (α := α)) right.crs))) (Rs.cmpS (Gen.iso19111.model.GeodeticCRS.name (α := α) left.crs) (Gen.iso19111.model.GeodeticCRS.name (α := α) right.crs))) hits
  return hits

@[nospecialize] def Gen.iso19111.identify.to_bound_with {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (hub : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.CoordinateOperation α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source hub transformation)

@[nospecialize] def Gen.iso19111.identify.to_bound {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (hub : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.CoordinateOperation α)) : (Gen.iso19111.model.Crs α) :=
  (Gen.iso19111.identify.to_bound_with (α := α)) source hub transformation

@[nospecialize] def Gen.iso19111.identify.identify_utm_zone {α : Type} [Num α] (source : (Gen.iso19111.model.ProjectedCRS α)) (base : (Array ((Gen.iso19111.model.Crs α) × Int))) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Option (Array ((Gen.iso19111.model.Crs α) × Int))) := do
  if ¬ (((Option.map (fun (factory'1 : (Gen.iso19111.factory.AuthorityFactory α)) => (Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1).isEmpty || (decide ((Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1) = "EPSG"))) factory).getD true) = true) then
    return (← none)
  let t'2 ← Gen.iso19111.model.Conversion.utm_zone (α := α) source.conversion
  let (zone, hemisphere) := t'2
  let t'3 := base
  if ¬ ((t'3.size = 1) ∧ (((match (Rs.idx t'3 0).1 with | Gen.iso19111.model.Crs.Geographic base_crs => true | _ => false) = true))) then
    return (← none)
  let (base_crs) := (match (Rs.idx t'3 0).1 with | Gen.iso19111.model.Crs.Geographic base_crs => (base_crs) | _ => default : (Gen.iso19111.model.GeographicCRS α))
  let confidence := (Rs.idx t'3 0).2
  if (confidence < (70 : Int)) ∨ (¬ (((Gen.iso19111.identify.easting_northing_metre (α := α)) source.coordinate_system) = true)) then
    return (← none)
  let base_crs'4 := Gen.iso19111.model.GeodeticCRS.Geographic base_crs
  let north := decide (hemisphere = Gen.iso19111.buildop.UtmHemisphere.North)
  let equivalent := fun (other : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeodeticCRS.is_equivalent_to_with (α := α) base_crs'4 (Gen.iso19111.model.GeodeticCRS.Geographic other) Gen.iso19111.equiv.Equivalence.Equivalent
  let mut t'5 : (String × (Gen.iso19111.model.GeographicCRS α) × Int) := default
  if (equivalent (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))) = true then
    let base_code := if north = true then (32600 : Int) else (32700 : Int)
    let code := base_code + zone
    t'5 := ("WGS 84 / UTM zone ", Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α), code)
  else
    if (((((decide ((1 : Int) ≤ zone) && decide (zone ≤ (22 : Int))) = true) ∨ (zone = (59 : Int))) ∨ (zone = (60 : Int))) ∧ (north = true)) ∧ ((equivalent (Gen.iso19111.model.GeographicCRS.epsg_4267 (α := α))) = true) then
      let code := if zone ≥ (59 : Int) then (((3370 : Int) + zone) - (59 : Int)) else ((26700 : Int) + zone)
      t'5 := ("NAD27 / UTM zone ", Gen.iso19111.model.GeographicCRS.epsg_4267 (α := α), code)
    else
      if (((((decide ((1 : Int) ≤ zone) && decide (zone ≤ (23 : Int))) = true) ∨ (zone = (59 : Int))) ∨ (zone = (60 : Int))) ∧ (north = true)) ∧ ((equivalent (Gen.iso19111.model.GeographicCRS.epsg_4269 (α := α))) = true) then
        let code := if zone ≥ (59 : Int) then (((3372 : Int) + zone) - (59 : Int)) else ((26900 : Int) + zone)
        t'5 := ("NAD83 / UTM zone ", Gen.iso19111.model.GeographicCRS.epsg_4269 (α := α), code)
      else
        return (← none)
  let (prefix', base_epsg, code) := t'5
  let name := prefix' ++ (toString zone) ++ (if north = true then "N" else "S")
  let crs := Gen.iso19111.model.ProjectedCRS.with_identifier (α := α) ((Gen.iso19111.model.ProjectedCRS.create (α := α)) name (Gen.iso19111.model.GeodeticCRS.Geographic base_epsg) source.conversion source.coordinate_system) "EPSG" (toString code)
  let confidence'6 := if name = (Gen.iso19111.model.ProjectedCRS.name (α := α) source) then (100 : Int) else (if ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name (Gen.iso19111.model.ProjectedCRS.name (α := α) source)) = true then (90 : Int) else (70 : Int))
  some #[(Gen.iso19111.model.Crs.Projected crs, confidence'6)]

end ProjModel
