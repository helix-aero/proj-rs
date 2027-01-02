-- Written by formal/extract from src/iso19111/bound_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_import.s01
import ProjModel.Gen.iso19111.bound_import.s02
import ProjModel.Gen.iso19111.bound_import.s03
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.wkt_import.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_import.bind_nadgrids {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (filename : String) : (Gen.iso19111.model.Crs α) :=
  (let source := (Gen.iso19111.bound_import.transformation_source_of (α := α)) crs; let target := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α)); let transformation := ({ (Gen.iso19111.bound_import.plain_transformation (α := α)) with identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.model.Crs.name (α := α) source) ++ " to WGS84"), method := (Gen.iso19111.bound_import.epsg_method (α := α)) "NTv2" "9615", parameters := #[({ name := "Latitude and longitude difference file", code_space := "EPSG", code := "8656", value := (Gen.iso19111.model.ParameterValue.filename (α := α)) filename } : (Gen.iso19111.model.Parameter α))], source := some source, target := some target } : (Gen.iso19111.model.Transformation α)); Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) crs target (Gen.iso19111.model.CoordinateOperation.Transformation transformation)))

@[nospecialize] def Gen.iso19111.bound_import.bind_geoid {α : Type} [Num α] (horizontal : (Gen.iso19111.model.Crs α)) (tokens : (Array (String × String))) (filename : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let datum_name := "unknown using geoidgrids=" ++ filename
  let vertical := Gen.iso19111.model.Crs.Vertical ((Gen.iso19111.bound_import.unknown_vertical (α := α)) datum_name unit)
  let t'1 ← (Gen.iso19111.bound_import.geoid_hub (α := α)) horizontal ((Gen.iso19111.projstring.token (α := α)) tokens "geoid_crs")
  let hub := Gen.iso19111.model.Crs.Geographic t'1
  let metre := Gen.iso19111.model.Crs.Vertical ((Gen.iso19111.bound_import.unknown_vertical (α := α)) datum_name (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))
  let transformation := ({ (Gen.iso19111.bound_import.plain_transformation (α := α)) with identified := (Gen.iso19111.model.Identified.named (α := α)) ("unknown to " ++ (Gen.iso19111.model.Crs.name (α := α) hub) ++ " ellipsoidal height"), method := (Gen.iso19111.model.OperationMethod.create (α := α)) "GravityRelatedHeight to Geographic3D" #[], parameters := #[({ name := "Geoid (height correction) model file", code_space := "EPSG", code := "8666", value := (Gen.iso19111.model.ParameterValue.filename (α := α)) filename } : (Gen.iso19111.model.Parameter α))], source := some metre, target := some hub } : (Gen.iso19111.model.Transformation α))
  return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) vertical hub (Gen.iso19111.model.CoordinateOperation.Transformation transformation))

@[nospecialize] def Gen.iso19111.bound_import.bind_towgs84_derived_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (axes : Int) (values : (Array α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  (let target := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α)); let three_d := decide (axes ≠ (2 : Int)); let (name, code) := match (decide ((Int.ofNat values.size) = (3 : Int)), three_d) with | (true, false) => ("Geocentric translations (geog2D domain)", "9603") | (true, true) => ("Geocentric translations (geog3D domain)", "1035") | (false, false) => ("Position Vector transformation (geog2D domain)", "9606") | (false, true) => ("Position Vector transformation (geog3D domain)", "1037"); let transformation := ({ (Gen.iso19111.bound_import.plain_transformation (α := α)) with identified := (Gen.iso19111.model.Identified.named (α := α)) ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) crs) ++ " to WGS84"), method := (Gen.iso19111.bound_import.epsg_method (α := α)) name code, parameters := (Gen.iso19111.wkt_import.helmert_parameters (α := α)) values, source := some crs, target := some target } : (Gen.iso19111.model.Transformation α)); .ok (Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) crs target (Gen.iso19111.model.CoordinateOperation.Transformation transformation))))

@[nospecialize] def Gen.iso19111.bound_import.bind_towgs84 {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (values : (Array α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  if ((Int.ofNat values.size) ≠ (3 : Int)) ∧ ((Int.ofNat values.size) ≠ (7 : Int)) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Invalid number of elements in TOWGS84Parameters")
  match crs with
  | Gen.iso19111.model.Crs.Derived derived =>
    if (Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Geographic then
      return (← (Gen.iso19111.bound_import.bind_towgs84_derived_geographic (α := α)) crs (Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.niche.DerivedCRS.coordinate_system' (α := α) derived)).size) values)
  | _ =>
    pure ()
  let t'3 ← Rs.okOr ((Gen.iso19111.bound_import.extract_geodetic (α := α)) crs) (Gen.iso19111.model.FactoryError.Invalid "Cannot find GeodeticCRS in sourceCRS of TOWGS84 transformation")
  let geodetic := t'3
  let geocentric := match geodetic with | Gen.iso19111.model.GeodeticCRS.Geocentric _ => true | _ => false
  let target := if geocentric = true then (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.epsg_4978 (α := α))) else (Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α)))
  let three_d := (!geocentric) && (decide ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) geodetic)).size) ≠ (2 : Int)))
  let (name, code) := match (decide ((Int.ofNat values.size) = (3 : Int)), geocentric, three_d) with | (true, true, _) => ("Geocentric translations (geocentric domain)", "1031") | (true, false, false) => ("Geocentric translations (geog2D domain)", "9603") | (true, false, true) => ("Geocentric translations (geog3D domain)", "1035") | (false, true, _) => ("Position Vector transformation (geocentric domain)", "1033") | (false, false, false) => ("Position Vector transformation (geog2D domain)", "9606") | (false, false, true) => ("Position Vector transformation (geog3D domain)", "1037")
  let source := (Gen.iso19111.bound_import.geodetic_as_crs (α := α)) geodetic
  let transformation := ({ (Gen.iso19111.bound_import.plain_transformation (α := α)) with identified := (Gen.iso19111.model.Identified.named (α := α)) ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to WGS84"), method := (Gen.iso19111.bound_import.epsg_method (α := α)) name code, parameters := (Gen.iso19111.wkt_import.helmert_parameters (α := α)) values, source := some source, target := some target } : (Gen.iso19111.model.Transformation α))
  return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) crs target (Gen.iso19111.model.CoordinateOperation.Transformation transformation))

@[nospecialize] def Gen.iso19111.bound_import.parse_towgs84 {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Array α)) := do
  let mut values : (Array α) := #[]
  for part in Rs.split text (Rs.pChar ',') do
    let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "Non numerical value in towgs84 clause") (Rs.parseF (Rs.trim part) : Except Unit α)
    values := values.push t'1
  match (db, if Int.ofNat values.size = (7 : Int) then Except.ok values else Except.error ()) with
  | (some db'2, .ok seven) =>
    let mut seven := seven
    let (t'3, t'4) ← Gen.iso19111.factory.DatabaseContext.to_wgs84_autocorrect_wrong_values (α := α) db'2 seven
    seven := t'4
    if t'3 = true then
      values := seven
  | _ =>
    pure ()
  return values

@[nospecialize] def Gen.iso19111.bound_import.bind_if_needed {α : Type} [Num α] (tokens : (Array (String × String))) (crs : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let nadgrids := (Gen.iso19111.projstring.token (α := α)) tokens "nadgrids"
  let towgs84 := (Gen.iso19111.projstring.token (α := α)) tokens "towgs84"
  let mut crs'1 := crs
  if (¬ (nadgrids.isEmpty = true)) ∧ (¬ (((Gen.iso19111.bound_import.ignores_nadgrids (α := α)) tokens) = true)) then
    crs'1 := (Gen.iso19111.bound_import.bind_nadgrids (α := α)) crs'1 nadgrids
  else
    if ¬ (towgs84.isEmpty = true) then
      let t'2 ← (Gen.iso19111.bound_import.parse_towgs84 (α := α)) towgs84 db
      let t'3 ← (Gen.iso19111.bound_import.bind_towgs84 (α := α)) crs'1 t'2
      crs'1 := t'3
  let geoidgrids := (Gen.iso19111.projstring.token (α := α)) tokens "geoidgrids"
  if geoidgrids.isEmpty = true then
    return crs'1
  let t'4 ← (Gen.iso19111.bound_import.build_unit (α := α)) tokens "vunits" "vto_meter"
  let unit := t'4
  let t'5 ← (Gen.iso19111.bound_import.bind_geoid (α := α)) crs'1 tokens geoidgrids unit
  let bound := t'5
  let t'6 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) "unknown" #[crs'1, bound]
  return Gen.iso19111.model.Crs.Compound t'6

end ProjModel
