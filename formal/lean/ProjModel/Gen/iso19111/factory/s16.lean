-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.projstring.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_by_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.objects_from_name (α := α) self name #["geodetic_crs"] mode (0 : Int) (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) => Except.map (fun (crs : (Gen.iso19111.model.GeodeticCRS α)) => Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Geodetic crs)) (Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) factory row.code))
  let found := t'1
  let mut out : (Array (Gen.iso19111.model.GeodeticCRS α)) := #[]
  for object in found do
    match object with
    | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Geodetic crs) =>
      out := out.push crs
    | _ =>
      pure ()
  return out

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (ellipsoid_auth : String) (ellipsoid_code : String) (crs_type : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) := do
  let mut sql := "SELECT geodetic_crs.auth_name, geodetic_crs.code FROM geodetic_crs JOIN geodetic_datum ON geodetic_crs.datum_auth_name = geodetic_datum.auth_name AND geodetic_crs.datum_code = geodetic_datum.code WHERE geodetic_datum.ellipsoid_auth_name = ? AND geodetic_datum.ellipsoid_code = ? AND geodetic_datum.deprecated = 0 AND geodetic_crs.deprecated = 0"
  let mut params := #[ellipsoid_auth, ellipsoid_code]
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " AND geodetic_crs.auth_name = ?"
    params := params.push self.authority
  if ¬ (crs_type.isEmpty = true) then
    sql := sql ++ " AND geodetic_crs.type = ?"
    params := params.push crs_type
  Gen.iso19111.factory.AuthorityFactory.collect_geodetic_crs (α := α) self sql params

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_compound_crs_by_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CompoundCRS α))) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.objects_from_name (α := α) self name #["compound_crs"] mode (0 : Int) (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) => Except.map (fun (crs : (Gen.iso19111.model.CompoundCRS α)) => Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Compound crs)) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs (α := α) factory row.code))
  let found := t'1
  let mut out : (Array (Gen.iso19111.model.CompoundCRS α)) := #[]
  for object in found do
    match object with
    | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Compound crs) =>
      out := out.push crs
    | _ =>
      pure ()
  return out

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (source_epoch : (Option α)) (target : (Gen.iso19111.model.Crs α)) (target_epoch : (Option α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let epochs := ({ source := source_epoch, target := target_epoch } : (Gen.iso19111.factory.Epochs α))
  let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_epochs (α := α) self source target epochs context
  let operations := t'1
  return operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.factory.with_epochs (α := α)) operation source_epoch target_epoch)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.projected_deriving_conversion {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (source : (String × String)) (target : (String × String)) : (Option (Gen.iso19111.model.Conversion α)) := do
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

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_from_coordinate_reference_system_codes_in {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (source : (String × String)) (target : (String × String)) (superseded : Gen.iso19111.factory.SupersededOperations) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let u_lookups := (Gen.iso19111.factory.SearchScope.lookups (α := α)) self.db
  match Gen.iso19111.factory.AuthorityFactory.projected_deriving_conversion (α := α) self source target with
  | some conversion =>
    return #[Gen.iso19111.model.CoordinateOperation.Conversion conversion]
  | _ =>
    pure ()
  (Gen.iso19111.factory.operations_between (α := α)) self.db self.authority source target (none, none) (match superseded with | Gen.iso19111.factory.SupersededOperations.Keep => Gen.iso19111.factory.RegistrySearch.Forward | Gen.iso19111.factory.SupersededOperations.Discard => Gen.iso19111.factory.RegistrySearch.ForwardWithoutSuperseded) Gen.iso19111.factory.AlternativeGridNames.Official

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_from_coordinate_reference_system_codes {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (source_code : String) (target_code : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.AuthorityFactory.create_from_coordinate_reference_system_codes_in (α := α) self (self.authority, source_code) (self.authority, target_code) Gen.iso19111.factory.SupersededOperations.Keep

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_from_crs_codes_with_intermediates {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (source : (String × String)) (target : (String × String)) (intermediates : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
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

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_object {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α)) := do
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

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.resolved_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  ((Gen.iso19111.factory.resolve_crs (α := α)) crs self).1

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_metadata {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) (target : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs (α := α) self (Gen.iso19111.coordinate_metadata.CoordinateMetadata.crs' (α := α) source) (Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch (α := α) source) (Gen.iso19111.coordinate_metadata.CoordinateMetadata.crs' (α := α) target) (Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch (α := α) target) context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operations_from_metadata {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs (α := α) self (Gen.iso19111.coordinate_metadata.CoordinateMetadata.crs' (α := α) source) (Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch (α := α) source) target none context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operations_to_metadata {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs (α := α) self source none (Gen.iso19111.coordinate_metadata.CoordinateMetadata.crs' (α := α) target) (Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch (α := α) target) context

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.wkt1_datum_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (datum_name : (Option String)) : String := Id.run do
  let datum_name'1 := datum_name.getD "unnamed"
  if datum_name'1 = "WGS_1984" then
    return "World Geodetic System 1984"
  if ¬ ((Rs.contains datum_name'1 (Rs.pChar '_')) = true) then
    return datum_name'1
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self ""
  match Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) factory datum_name'1 #[Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame] Gen.iso19111.factory.NameMatch.Approximate (1 : Int) with
  | .ok found =>
    match Rs.getO found 0 with
    | some (Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic frame)) =>
      if ((Gen.iso19111.equiv.equivalent_name (α := α)) datum_name'1 (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame)) = true then
        return Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame
      match Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame) 0 with
      | some identifier =>
        let aliases := Gen.iso19111.factory.DatabaseContext.get_aliases (α := α) self (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) "geodetic_datum" ""
        if (aliases.any (fun (alias : String) => (Gen.iso19111.equiv.equivalent_name (α := α)) datum_name'1 alias)) = true then
          return Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame
      | _ =>
        pure ()
    | _ =>
      pure ()
  | _ =>
    pure ()
  match Gen.iso19111.factory.AuthorityFactory.official_name_from_alias (α := α) factory datum_name'1 (some "geodetic_datum") none Gen.iso19111.factory.NameSpelling.Equivalent with
  | .ok (some official) =>
    return official.name
  | _ =>
    pure ()
  return datum_name'1

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.geodetic_reference_frame {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (parts : (Gen.iso19111.factory.GeodeticComponents α)) : (Gen.iso19111.model.GeodeticReferenceFrame α) := Id.run do
  let angular := (Gen.iso19111.factory.angular_unit (α := α)) parts.angular_unit_name parts.angular_unit_to_radian
  let ellipsoid_name := parts.ellipsoid_name.getD "unnamed"
  let mut ellipsoid := if Num.eq parts.inverse_flattening (0.0 : α) then ((Gen.iso19111.model.Ellipsoid.create_two_axis (α := α)) ellipsoid_name parts.semi_major_metre parts.semi_major_metre) else ((Gen.iso19111.model.Ellipsoid.create_flattened_sphere (α := α)) ellipsoid_name parts.semi_major_metre parts.inverse_flattening)
  ellipsoid := ({ ellipsoid with body := (Gen.iso19111.projstring.guess_body_in (α := α)) parts.semi_major_metre (some self) } : (Gen.iso19111.model.Ellipsoid α))
  let meridian_name : String := (let t'1 := parts.prime_meridian_name; match t'1 with | some name => name | none => (if ((Num.eq parts.prime_meridian_offset (0.0 : α)) ∧ (ellipsoid.body = "Earth")) then "Greenwich" else (match t'1 with | none => (if (Num.eq parts.prime_meridian_offset (0.0 : α)) then "Reference meridian" else (match t'1 with | none => "unnamed" | _ => default)) | _ => (match t'1 with | none => "unnamed" | _ => default))) | _ => (match t'1 with | none => (if (Num.eq parts.prime_meridian_offset (0.0 : α)) then "Reference meridian" else (match t'1 with | none => "unnamed" | _ => default)) | _ => (match t'1 with | none => "unnamed" | _ => default)))
  return (Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) (Gen.iso19111.factory.DatabaseContext.wkt1_datum_name (α := α) self parts.datum_name) ellipsoid ({ identified := (Gen.iso19111.model.Identified.named (α := α)) meridian_name, longitude := ({ value := parts.prime_meridian_offset, unit := angular } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.PrimeMeridian α))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.create_geocentric_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (parts : (Gen.iso19111.factory.GeodeticComponents α)) (linear_unit_name : (Option String)) (linear_unit_to_metre : α) : (Gen.iso19111.model.GeodeticCRS α) := Id.run do
  let (name, deprecated) := (Gen.iso19111.factory.object_name (α := α)) parts.crs_name
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  identified := ({ identified with deprecated := deprecated } : (Gen.iso19111.model.Identified α))
  return Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := identified, datum := some (Gen.iso19111.factory.DatabaseContext.geodetic_reference_frame (α := α) self parts), ensemble := none, coordinate_system := (Gen.iso19111.model.CartesianCS.create_geocentric (α := α)) ((Gen.iso19111.factory.linear_unit (α := α)) linear_unit_name linear_unit_to_metre) } : (Gen.iso19111.model.GeocentricCRS α))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.create_geographic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (parts : (Gen.iso19111.factory.GeodeticComponents α)) (coordinate_system : (Gen.iso19111.model.EllipsoidalCS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let (name, deprecated) := (Gen.iso19111.factory.object_name (α := α)) parts.crs_name
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  identified := ({ identified with deprecated := deprecated } : (Gen.iso19111.model.Identified α))
  return ({ identified := identified, datum := some (Gen.iso19111.factory.DatabaseContext.geodetic_reference_frame (α := α) self parts), ensemble := none, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))

end ProjModel
