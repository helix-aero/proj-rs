-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.json.UserObject (α : Type) where
  | Crs (f0 : (Gen.iso19111.model.Crs α))
  | GeodeticDatum (f0 : (Gen.iso19111.model.GeodeticReferenceFrame α))
  | VerticalDatum (f0 : (Gen.iso19111.model.VerticalReferenceFrame α))
  | ParametricDatum (f0 : (Gen.iso19111.niche.ParametricDatum α))
  | EngineeringDatum (f0 : (Gen.iso19111.model.EngineeringDatum α))
  | TemporalDatum (f0 : (Gen.iso19111.niche.TemporalDatum α))
  | Ensemble (f0 : (Gen.iso19111.model.DatumEnsemble α))
  | PrimeMeridian (f0 : (Gen.iso19111.model.PrimeMeridian α))
  | Ellipsoid (f0 : (Gen.iso19111.model.Ellipsoid α))
  | Operation (f0 : (Gen.iso19111.model.CoordinateOperation α))
  | CoordinateMetadata (f0 : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.json.vertical_renamed {α : Type} [Num α] (base_name : String) (method : (Gen.iso19111.model.OperationMethod α)) (unit_name : String) : (Option String) := Id.run do
  let method_code := Gen.iso19111.model.OperationMethod.epsg_number (α := α) method
  let mut new_name := base_name
  let mut unit_suffix : String := ""
  for suffix in #[" (ft)", " (ftUS)"] do
    match Rs.stripSuffix new_name (Rs.pStr suffix) with
    | some stripped =>
      unit_suffix := suffix
      new_name := stripped
      break
    | _ =>
      pure ()
  match method_code with
  | 1069 | 1104 =>
    match unit_name with
    | "metre" =>
      return some new_name
    | "foot" =>
      return some (new_name ++ " (ft)")
    | "US survey foot" =>
      return some (new_name ++ " (ftUS)")
    | _ =>
      return none
  | 1068 =>
    match Rs.stripSuffix new_name (Rs.pStr " height") with
    | some stem =>
      return some (stem ++ " depth" ++ unit_suffix)
    | _ =>
      return Option.map (fun (stem : String) => stem ++ " height" ++ unit_suffix) (Rs.stripSuffix new_name (Rs.pStr " depth"))
  | _ =>
    return none

@[nospecialize] def Gen.iso19111.json.user_object_of {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let mut t'1 : (Gen.iso19111.json.UserObject α) := default
  match object with
  | Gen.iso19111.factory.AuthorityObject.Crs crs =>
    t'1 := Gen.iso19111.json.UserObject.Crs crs
  | Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian =>
    t'1 := Gen.iso19111.json.UserObject.PrimeMeridian meridian
  | Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid =>
    t'1 := Gen.iso19111.json.UserObject.Ellipsoid ellipsoid
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic frame) =>
    t'1 := Gen.iso19111.json.UserObject.GeodeticDatum frame
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical frame) =>
    t'1 := Gen.iso19111.json.UserObject.VerticalDatum frame
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering datum) =>
    t'1 := Gen.iso19111.json.UserObject.EngineeringDatum datum
  | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble =>
    t'1 := Gen.iso19111.json.UserObject.Ensemble ensemble
  | Gen.iso19111.factory.AuthorityObject.Operation operation =>
    t'1 := Gen.iso19111.json.UserObject.Operation operation
  | Gen.iso19111.factory.AuthorityObject.Extent _ | Gen.iso19111.factory.AuthorityObject.Unit _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid "not an object of createFromUserInput")
  return t'1

@[nospecialize] def Gen.iso19111.json.crs_ident {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Gen.iso19111.json.Ident :=
  match crs with | Gen.iso19111.model.Crs.Geographic crs'1 | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'1) => (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.GeographicCRS.identifiers (α := α) crs'1) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs'2) => (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.GeocentricCRS.identifiers (α := α) crs'2) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs'3) => (Gen.iso19111.json.ident (α := α)) crs'3.identified.identifiers | Gen.iso19111.model.Crs.Projected crs'4 => (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) crs'4) | Gen.iso19111.model.Crs.Vertical crs'5 => (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.VerticalCRS.identifiers (α := α) crs'5) | Gen.iso19111.model.Crs.Compound crs'6 => (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.CompoundCRS.identifiers (α := α) crs'6) | Gen.iso19111.model.Crs.Bound _ => Gen.iso19111.json.Ident.Lacks | Gen.iso19111.model.Crs.Engineering crs'7 => (Gen.iso19111.json.ident (α := α)) crs'7.identified.identifiers | Gen.iso19111.model.Crs.DerivedProjected crs'8 => (Gen.iso19111.json.ident (α := α)) crs'8.identified.identifiers | Gen.iso19111.model.Crs.Temporal crs'9 => (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.niche.TemporalCRS.identifiers (α := α) crs'9) | Gen.iso19111.model.Crs.Parametric crs'10 => (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.niche.ParametricCRS.identifiers (α := α) crs'10) | Gen.iso19111.model.Crs.Derived crs'11 => (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.niche.DerivedCRS.identifiers (α := α) crs'11)

@[nospecialize] def Gen.iso19111.json.derived_json_type {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) : String :=
  (let t'1 := Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs; match t'1 with | Gen.iso19111.model.Crs.Vertical _ => "DerivedVerticalCRS" | Gen.iso19111.model.Crs.Engineering _ => "DerivedEngineeringCRS" | Gen.iso19111.model.Crs.Parametric _ => "DerivedParametricCRS" | Gen.iso19111.model.Crs.Temporal _ => "DerivedTemporalCRS" | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => (if ((match Gen.iso19111.niche.DerivedCRS.coordinate_system' (α := α) crs with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ => true | _ => false) = true) then "DerivedGeographicCRS" else (match t'1 with | _ => "DerivedGeodeticCRS")) | _ => (match t'1 with | _ => "DerivedGeodeticCRS"))

@[nospecialize] def Gen.iso19111.json.interpolation_parameter {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : (Option (Gen.iso19111.model.Parameter α)) := do
  let t'1 ← Gen.iso19111.model.Conversion.interpolation_crs (α := α) conversion
  let crs := t'1
  let already := (Gen.iso19111.model.Conversion.parameters' (α := α) conversion).any (fun (parameter : (Gen.iso19111.model.Parameter α)) => (decide ((Gen.iso19111.model.Parameter.code_space' (α := α) parameter) = "EPSG")) && (match Gen.iso19111.model.Parameter.code' (α := α) parameter with | "1048" | "1037" => true | _ => false))
  if already = true then
    return (← none)
  let t'2 ← (Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG").bind (fun (identifier : Gen.iso19111.model.Identifier) => (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Gen.iso19111.model.Identifier.code' (α := α) identifier)).toOption)
  let code := t'2
  let (name, parameter_code) := if (Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) = "1046" then ("EPSG code for Horizontal CRS", "1037") else ("EPSG code for Interpolation CRS", "1048")
  some ({ name := name, code_space := "EPSG", code := parameter_code, value := Gen.iso19111.model.ParameterValue.Integer code } : (Gen.iso19111.model.Parameter α))

end ProjModel
