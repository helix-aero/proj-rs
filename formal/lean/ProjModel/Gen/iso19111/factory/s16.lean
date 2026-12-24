-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.compound.s12
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (ellipsoid_auth : String) (ellipsoid_code : String) (crs_type : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) := do
  let mut sql := "SELECT geodetic_crs.auth_name, geodetic_crs.code FROM geodetic_crs JOIN geodetic_datum ON geodetic_crs.datum_auth_name = geodetic_datum.auth_name AND geodetic_crs.datum_code = geodetic_datum.code WHERE geodetic_datum.ellipsoid_auth_name = ? AND geodetic_datum.ellipsoid_code = ? AND geodetic_datum.deprecated = 0 AND geodetic_crs.deprecated = 0"
  let mut params := #[ellipsoid_auth, ellipsoid_code]
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " AND geodetic_crs.auth_name = ?"
    params := params.push self.authority
  if ¬ (crs_type.isEmpty = true) then
    sql := sql ++ " AND geodetic_crs.type = ?"
    params := params.push crs_type
  Gen.iso19111.factory.AuthorityFactory.collect_geodetic_crs (α := α) self sql params

def Gen.iso19111.factory.grid_name_operations {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (grid : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) context.db "SELECT auth_name, code FROM grid_transformation WHERE grid_name = ? OR grid_name IN (SELECT original_grid_name FROM grid_alternatives WHERE proj_grid_name = ?) ORDER BY auth_name, code" #[grid, grid]
  let rows := t'1
  Rs.sequence (rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) Gen.iso19111.factory.AlternativeGridNames.Proj))

def Gen.iso19111.factory.geoid_model_operations {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) context.db "SELECT operation_auth_name, operation_code FROM geoid_model WHERE name = ?" #[name]
  let rows := t'1
  Rs.sequence (rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) Gen.iso19111.factory.AlternativeGridNames.Proj))

def Gen.iso19111.factory.registered_operation {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (authority : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db authority) code Gen.iso19111.factory.AlternativeGridNames.Proj

def Gen.iso19111.factory.candidate_geodetic_crs {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (context_authority : String) (datum : (String × String)) (crs : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.Crs α)) :=
  (let authority := (let t'1 := Gen.iso19111.model.Crs.identifiers (α := α) crs; (let part__2 := t'1; if ((part__2.size = 1)) ∧ (let only := Rs.idx part__2 0; ((Gen.iso19111.model.Identifier.code_space' (α := α) only) = datum.1)) then (let only := Rs.idx part__2 0; datum.1) else (match t'1 with | _ => context_authority))); ((Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) datum.1 datum.2 "").toOption.getD default).map (Gen.iso19111.model.Crs.from_GeodeticCRS (α := α)))

def Gen.iso19111.factory.point_motion_candidates {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Transformation α))) := do
  let some geodetic := (Gen.iso19111.factory.geodetic_of_crs (α := α)) crs
    | return #[]
  Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db context.authority) geodetic Gen.iso19111.factory.AlternativeGridNames.Proj

def Gen.iso19111.factory.promote_crs_to_3d {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic => Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db (α := α) geographic (some db)) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db (α := α) geographic (some db))) | other => other

partial def Gen.iso19111.factory.promote_operation_to_3d {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let promote := fun (crs : (Option (Gen.iso19111.model.Crs α))) => Option.map (fun (crs'1 : (Gen.iso19111.model.Crs α)) => (Gen.iso19111.factory.promote_crs_to_3d (α := α)) crs'1 db) crs
  let t'2 := operation
  match t'2 with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let mut transformation := transformation
    transformation := ({ transformation with source := promote transformation.source } : (Gen.iso19111.model.Transformation α))
    transformation := ({ transformation with target := promote transformation.target } : (Gen.iso19111.model.Transformation α))
    return Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with steps := concatenated.steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => ({ operation := (Gen.iso19111.factory.promote_operation_to_3d (α := α)) step.operation db, reverse := step.reverse } : (Gen.iso19111.model.ConcatenatedStep α))) } : (Gen.iso19111.model.ConcatenatedOperation α))
    return Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    let part__6 := t'2
    if ((match part__6 with | Gen.iso19111.model.CoordinateOperation.Conversion _ => true | _ => false) = true) then
      let other := part__6
      return other
    else
      return default

def Gen.iso19111.factory.promote_pivot_operation_to_3d {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  (let t'1 := operation; match t'1 with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (if (concatenated.proj_based.isNone = true) then (let steps := concatenated.steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (Gen.iso19111.factory.promote_operation_to_3d (α := α)) (Gen.iso19111.model.ConcatenatedStep.oriented_operation (α := α) step) db); (Gen.iso19111.compound.compute_metadata_unchecked (α := α)) steps) else (match t'1 with | other => (Gen.iso19111.factory.promote_operation_to_3d (α := α)) other db)) | _ => (match t'1 with | other => (Gen.iso19111.factory.promote_operation_to_3d (α := α)) other db))

partial def Gen.iso19111.factory.resolve_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : ((Gen.iso19111.model.Crs α) × (Option (Gen.iso19111.model.ObjectDomain α)) × Bool) := Id.run do
  let mut extent := (Gen.iso19111.factory.crs_extent (α := α)) crs
  if context.registry ≠ Gen.iso19111.factory.RegistryUse.Database then
    return (Gen.iso19111.model.Crs.share (α := α) crs, extent, false)
  let original_has_extent := extent.isSome
  let approximate := extent.isNone || (match crs with | Gen.iso19111.model.Crs.Compound _ => true | _ => false)
  let mut t'1 : Gen.iso19111.factory.ObjectType := default
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) =>
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int) then
      t'1 := Gen.iso19111.factory.ObjectType.Geographic2dCrs
    else
      t'1 := Gen.iso19111.factory.ObjectType.Geographic3dCrs
  | Gen.iso19111.model.Crs.Projected _ =>
    t'1 := Gen.iso19111.factory.ObjectType.ProjectedCrs
  | Gen.iso19111.model.Crs.Compound _ =>
    t'1 := Gen.iso19111.factory.ObjectType.CompoundCrs
  | _ =>
    return (Gen.iso19111.model.Crs.share (α := α) crs, extent, false)
  let object_type := t'1
  let axis_directions : ((Gen.iso19111.model.Crs α) → (Array String)) := fun (crs'6 : (Gen.iso19111.model.Crs α)) => (Option.map (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.direction' (α := α) axis)) ((Gen.iso19111.factory.geographic_of (α := α)) crs'6)).getD default
  let equivalent := fun (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) => (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) left right Gen.iso19111.equiv.Equivalence.Equivalent) || ((Gen.iso19111.model.Crs.is_equivalent_to_db (α := α) left right context.db) && (decide ((axis_directions left) = (axis_directions right))))
  let has_geoid : Bool := match crs with | Gen.iso19111.model.Crs.Compound compound => (if ((let part__7 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound; if ((part__7.size = 2) ∧ ((match Rs.idx part__7 1 with | Gen.iso19111.model.Crs.Vertical vertical => true | _ => false) = true)) ∧ (let (vertical) := (match Rs.idx part__7 1 with | Gen.iso19111.model.Crs.Vertical vertical => (vertical) | _ => default : (Gen.iso19111.model.VerticalCRS α)); (¬ ((Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vertical).isEmpty = true))) then (let (vertical) := (match Rs.idx part__7 1 with | Gen.iso19111.model.Crs.Vertical vertical => (vertical) | _ => default : (Gen.iso19111.model.VerticalCRS α)); true) else (match Gen.iso19111.model.CompoundCRS.components' (α := α) compound with | _ => false)) = true) then true else (match crs with | _ => false)) | _ => (match crs with | _ => false)
  match Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0 with
  | some id' =>
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db (Gen.iso19111.model.Identifier.code_space' (α := α) id')
    match Gen.iso19111.factory.AuthorityFactory.create_shared_crs (α := α) factory (Gen.iso19111.model.Identifier.code' (α := α) id') with
    | .ok resolved =>
      let mut changed := false
      if approximate = true then
        match (Gen.iso19111.factory.crs_extent (α := α)) resolved with
        | some registered =>
          extent := some registered
          changed := !original_has_extent
        | _ =>
          pure ()
      if ((equivalent resolved crs) = true) ∧ (¬ (has_geoid = true)) then
        return (resolved, extent, true)
      return (Gen.iso19111.model.Crs.share (α := α) crs, extent, changed)
    | _ =>
      pure ()
    return (Gen.iso19111.model.Crs.share (α := α) crs, extent, false)
  | _ =>
    pure ()
  let name := Gen.iso19111.model.Crs.name (α := α) crs
  if (name ≠ "unknown") ∧ (name ≠ "unnamed") then
    let authority := if context.authority = "any" then "" else context.authority
    match Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db authority) name #[object_type] Gen.iso19111.factory.NameMatch.Exact (2 : Int) with
    | .ok matches' =>
      let t'10 := matches'
      let part__11 := t'10
      if ((part__11.size = 1) ∧ ((match Rs.idx part__11 0 with | Gen.iso19111.factory.AuthorityObject.Crs found => true | _ => false) = true)) then
        let (found) := (match Rs.idx part__11 0 with | Gen.iso19111.factory.AuthorityObject.Crs found => (found) | _ => default : (Gen.iso19111.model.Crs α))
        let mut changed := false
        if approximate = true then
          match (Gen.iso19111.factory.crs_extent (α := α)) found with
          | some registered =>
            extent := some registered
            changed := !original_has_extent
          | _ =>
            pure ()
        if ((equivalent found crs) = true) ∧ (¬ (has_geoid = true)) then
          return (found, extent, true)
        if ¬ ((match crs with | Gen.iso19111.model.Crs.Compound _ => true | _ => false) = true) then
          return (Gen.iso19111.model.Crs.share (α := α) crs, extent, changed)
      else
        match t'10 with
        | _ =>
          pure ()
    | _ =>
      pure ()
  match crs with
  | Gen.iso19111.model.Crs.Compound compound =>
    if approximate = true then
      let mut resolved : (Option (Gen.iso19111.model.ObjectDomain α)) := none
      for component in Gen.iso19111.model.CompoundCRS.components' (α := α) compound do
        let (_, component_extent, _) := (Gen.iso19111.factory.resolve_crs (α := α)) component context
        resolved := match (resolved, component_extent) with | (some sofar, some part) => (Gen.iso19111.factory.intersect_extents (α := α)) sofar part | (none, some part) => some part | (sofar, none) => sofar
      let changed := decide ((match resolved, extent with | some x, some y => (Gen.iso19111.model.ObjectDomain.beq (α := α) x y) | none, none => true | _, _ => false) = false)
      return (Gen.iso19111.model.Crs.share (α := α) crs, resolved, changed)
  | _ =>
    pure ()
  return (Gen.iso19111.model.Crs.share (α := α) crs, extent, false)

def Gen.iso19111.factory.AuthorityFactory.projected_deriving_conversion {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (source : (String × String)) (target : (String × String)) : (Option (Gen.iso19111.model.Conversion α)) := do
  if target.1.isEmpty = true then
    return (← none)
  let t'1 ← (Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db target.1) target.2).toOption
  let projected := t'1
  let base := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected
  let is_source := source.1.isEmpty || ((Option.map (fun (id' : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) id') = source.1)) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) id') = source.2))) (Rs.getO (Gen.iso19111.model.GeodeticCRS.identifiers (α := α) base) 0)).getD false)
  if ¬ (is_source = true) then
    return (← none)
  let mut conversion := Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected
  if (((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true) ∧ (((Option.map (fun (id' : Gen.iso19111.model.Identifier) => decide ((Gen.iso19111.model.Identifier.code_space' (α := α) id') ≠ self.authority)) (Rs.getO (Gen.iso19111.model.Conversion.identifiers (α := α) conversion) 0)).getD false) = true) then
    return (← none)
  conversion := ({ conversion with source := some (Gen.iso19111.model.Crs.Geodetic base) } : (Gen.iso19111.model.Conversion α))
  conversion := ({ conversion with target := some (Gen.iso19111.model.Crs.Projected projected) } : (Gen.iso19111.model.Conversion α))
  some conversion

def Gen.iso19111.factory.AuthorityFactory.create_from_coordinate_reference_system_codes_in {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (source : (String × String)) (target : (String × String)) (superseded : Gen.iso19111.factory.SupersededOperations) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let u_lookups := (Gen.iso19111.factory.SearchScope.lookups (α := α)) self.db
  match Gen.iso19111.factory.AuthorityFactory.projected_deriving_conversion (α := α) self source target with
  | some conversion =>
    return #[Gen.iso19111.model.CoordinateOperation.Conversion conversion]
  | _ =>
    pure ()
  (Gen.iso19111.factory.operations_between (α := α)) self.db self.authority source target (none, none) (match superseded with | Gen.iso19111.factory.SupersededOperations.Keep => Gen.iso19111.factory.RegistrySearch.Forward | Gen.iso19111.factory.SupersededOperations.Discard => Gen.iso19111.factory.RegistrySearch.ForwardWithoutSuperseded) Gen.iso19111.factory.AlternativeGridNames.Official

def Gen.iso19111.factory.AuthorityFactory.create_from_coordinate_reference_system_codes {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (source_code : String) (target_code : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.AuthorityFactory.create_from_coordinate_reference_system_codes_in (α := α) self (self.authority, source_code) (self.authority, target_code) Gen.iso19111.factory.SupersededOperations.Keep

def Gen.iso19111.factory.AuthorityFactory.create_from_crs_codes_with_intermediates {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (source : (String × String)) (target : (String × String)) (intermediates : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if source = target then
    return #[]
  let u_lookups := (Gen.iso19111.factory.SearchScope.lookups (α := α)) self.db
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db source.1) source.2
  let source_crs := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db target.1) target.2
  let target_crs := t'2
  let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) self.db self.authority
  context := ({ context with superseded := Gen.iso19111.factory.SupersededOperations.Keep } : (Gen.iso19111.factory.CoordinateOperationContext α))
  context := ({ context with grid_names := Gen.iso19111.factory.AlternativeGridNames.Official } : (Gen.iso19111.factory.CoordinateOperationContext α))
  (Gen.iso19111.factory.crs_codes_intermediate_operations (α := α)) source_crs target_crs context (Gen.iso19111.factory.PivotScope.Listed intermediates)

def Gen.iso19111.factory.AuthorityFactory.create_object {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT table_name, type FROM object_view WHERE auth_name = ? AND code = ?" #[self.authority, code]
  let rows := t'1
  if rows.isEmpty = true then
    throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "object" self.authority code)
  if (Int.ofNat rows.size) ≠ (1 : Int) then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "object" self.authority code "more than one object matches this code")
  let table := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (0 : Int)) (0 : Int))
  let kind := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (0 : Int)) (1 : Int))
  let mut t'2 : (Gen.iso19111.factory.AuthorityObject α) := default
  let t'3 := table
  match t'3 with
  | "extent" =>
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_extent (α := α) self code
    t'2 := Gen.iso19111.factory.AuthorityObject.Extent t'5
  | "unit_of_measure" =>
    let t'7 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) self code
    t'2 := Gen.iso19111.factory.AuthorityObject.Unit t'7
  | "prime_meridian" =>
    let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_prime_meridian (α := α) self code
    t'2 := Gen.iso19111.factory.AuthorityObject.PrimeMeridian t'9
  | "ellipsoid" =>
    let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) self code
    t'2 := Gen.iso19111.factory.AuthorityObject.Ellipsoid t'11
  | "geodetic_datum" =>
    if (kind = "ensemble") then
      let t'13 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) self code
      t'2 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble t'13
    else
      match t'3 with
      | "geodetic_datum" =>
        let t'15 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'15)
      | "vertical_datum" =>
        if (kind = "ensemble") then
          let t'17 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble t'17
        else
          match t'3 with
          | "vertical_datum" =>
            let t'19 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'19)
          | "engineering_datum" =>
            let t'21 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering t'21)
          | "geodetic_crs" =>
            let t'23 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) t'23)
          | "vertical_crs" =>
            let t'25 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Vertical t'25)
          | "projected_crs" =>
            let t'27 ← Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected t'27)
          | "compound_crs" =>
            let t'29 ← Gen.iso19111.factory.AuthorityFactory.create_compound_crs (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Compound t'29)
          | "engineering_crs" =>
            let t'31 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_crs (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Engineering t'31)
          | "derived_projected_crs" =>
            let t'33 ← Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.DerivedProjected t'33)
          | "conversion" =>
            let t'35 ← Gen.iso19111.factory.AuthorityFactory.create_conversion (α := α) self code
            t'2 := Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion t'35)
          | "helmert_transformation" | "grid_transformation" | "other_transformation" | "concatenated_operation" =>
            let t'37 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) self code Gen.iso19111.factory.AlternativeGridNames.Proj
            t'2 := Gen.iso19111.factory.AuthorityObject.Operation t'37
          | other =>
            throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "object" self.authority code ("unhandled table " ++ other))
      | _ =>
        match t'3 with
        | "vertical_datum" =>
          let t'40 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'40)
        | "engineering_datum" =>
          let t'42 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering t'42)
        | "geodetic_crs" =>
          let t'44 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) t'44)
        | "vertical_crs" =>
          let t'46 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Vertical t'46)
        | "projected_crs" =>
          let t'48 ← Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected t'48)
        | "compound_crs" =>
          let t'50 ← Gen.iso19111.factory.AuthorityFactory.create_compound_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Compound t'50)
        | "engineering_crs" =>
          let t'52 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Engineering t'52)
        | "derived_projected_crs" =>
          let t'54 ← Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.DerivedProjected t'54)
        | "conversion" =>
          let t'56 ← Gen.iso19111.factory.AuthorityFactory.create_conversion (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion t'56)
        | "helmert_transformation" | "grid_transformation" | "other_transformation" | "concatenated_operation" =>
          let t'58 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) self code Gen.iso19111.factory.AlternativeGridNames.Proj
          t'2 := Gen.iso19111.factory.AuthorityObject.Operation t'58
        | other =>
          throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "object" self.authority code ("unhandled table " ++ other))
  | _ =>
    match t'3 with
    | "geodetic_datum" =>
      let t'61 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) self code
      t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'61)
    | "vertical_datum" =>
      if (kind = "ensemble") then
        let t'63 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble t'63
      else
        match t'3 with
        | "vertical_datum" =>
          let t'65 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'65)
        | "engineering_datum" =>
          let t'67 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering t'67)
        | "geodetic_crs" =>
          let t'69 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) t'69)
        | "vertical_crs" =>
          let t'71 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Vertical t'71)
        | "projected_crs" =>
          let t'73 ← Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected t'73)
        | "compound_crs" =>
          let t'75 ← Gen.iso19111.factory.AuthorityFactory.create_compound_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Compound t'75)
        | "engineering_crs" =>
          let t'77 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Engineering t'77)
        | "derived_projected_crs" =>
          let t'79 ← Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.DerivedProjected t'79)
        | "conversion" =>
          let t'81 ← Gen.iso19111.factory.AuthorityFactory.create_conversion (α := α) self code
          t'2 := Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion t'81)
        | "helmert_transformation" | "grid_transformation" | "other_transformation" | "concatenated_operation" =>
          let t'83 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) self code Gen.iso19111.factory.AlternativeGridNames.Proj
          t'2 := Gen.iso19111.factory.AuthorityObject.Operation t'83
        | other =>
          throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "object" self.authority code ("unhandled table " ++ other))
    | _ =>
      match t'3 with
      | "vertical_datum" =>
        let t'86 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'86)
      | "engineering_datum" =>
        let t'88 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering t'88)
      | "geodetic_crs" =>
        let t'90 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) t'90)
      | "vertical_crs" =>
        let t'92 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Vertical t'92)
      | "projected_crs" =>
        let t'94 ← Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected t'94)
      | "compound_crs" =>
        let t'96 ← Gen.iso19111.factory.AuthorityFactory.create_compound_crs (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Compound t'96)
      | "engineering_crs" =>
        let t'98 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_crs (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Engineering t'98)
      | "derived_projected_crs" =>
        let t'100 ← Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.DerivedProjected t'100)
      | "conversion" =>
        let t'102 ← Gen.iso19111.factory.AuthorityFactory.create_conversion (α := α) self code
        t'2 := Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion t'102)
      | "helmert_transformation" | "grid_transformation" | "other_transformation" | "concatenated_operation" =>
        let t'104 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) self code Gen.iso19111.factory.AlternativeGridNames.Proj
        t'2 := Gen.iso19111.factory.AuthorityObject.Operation t'104
      | other =>
        throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "object" self.authority code ("unhandled table " ++ other))
  let object := t'2
  return object

def Gen.iso19111.factory.CoordinateOperationContext.resolved_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  ((Gen.iso19111.factory.resolve_crs (α := α)) crs self).1

def Gen.iso19111.factory.load_named {α : Type} [Num α] (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) (types : (Array Gen.iso19111.factory.ObjectType)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α)) := do
  let (table, filter) := (Rs.splitOnce row.table (Rs.pChar ':')).getD (row.table, "")
  let code := row.code
  let ensemble_allowed := types.isEmpty || (types.contains Gen.iso19111.factory.ObjectType.DatumEnsemble)
  let mut t'1 : (Gen.iso19111.factory.AuthorityObject α) := default
  let t'2 := (table, filter)
  match t'2 with
  | ("prime_meridian", _) =>
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_prime_meridian (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.PrimeMeridian t'3
  | ("conversion", _) =>
    let t'4 ← Gen.iso19111.factory.AuthorityFactory.create_conversion (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion t'4)
  | ("helmert_transformation", _) | ("grid_transformation", _) | ("other_transformation", _) | ("concatenated_operation", _) =>
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) factory code Gen.iso19111.factory.AlternativeGridNames.Proj
    t'1 := Gen.iso19111.factory.AuthorityObject.Operation t'5
  | ("ellipsoid", _) =>
    let t'6 ← Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.Ellipsoid t'6
  | ("geodetic_datum", "ensemble") | ("vertical_datum", "ensemble") =>
    let t'7 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble t'7
  | ("geodetic_datum", "") =>
    if (ensemble_allowed = true) then
      match Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) factory code with
      | .ok ensemble =>
        t'1 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble
      | .error _ =>
        let t'8 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'8)
    else
      match t'2 with
      | ("geodetic_datum", _) =>
        let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'9)
      | ("vertical_datum", _) =>
        let t'10 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'10)
      | ("engineering_datum", _) =>
        let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering t'11)
      | ("geodetic_crs", _) | ("projected_crs", _) | ("vertical_crs", _) | ("compound_crs", _) | ("engineering_crs", _) | ("derived_projected_crs", _) =>
        let t'12 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Crs t'12
      | _ =>
        throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "object" row.authority code)
  | _ =>
    match t'2 with
    | ("geodetic_datum", _) =>
      let t'13 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) factory code
      t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'13)
    | ("vertical_datum", _) =>
      let t'14 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) factory code
      t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'14)
    | ("engineering_datum", _) =>
      let t'15 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) factory code
      t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering t'15)
    | ("geodetic_crs", _) | ("projected_crs", _) | ("vertical_crs", _) | ("compound_crs", _) | ("engineering_crs", _) | ("derived_projected_crs", _) =>
      let t'16 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) factory code
      t'1 := Gen.iso19111.factory.AuthorityObject.Crs t'16
    | _ =>
      throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "object" row.authority code)
  return t'1

end ProjModel
