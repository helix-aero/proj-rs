-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt_import.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json.require_database {α : Type} [Num α] (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatabaseContext α)) :=
  Rs.okOr db (Gen.iso19111.model.FactoryError.Format "no database context specified")

@[nospecialize] def Gen.iso19111.json.auto_conversion {α : Type} [Num α] (method : Int) (longitude : α) (latitude : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let props := Gen.iso19111.buildop.OpProps.new (α := α)
  let mut t'1 : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := default
  match method with
  | 42001 =>
    if ¬ ((longitude ≥ (-180.0 : α)) ∧ (longitude < (180.0 : α))) then
      throw (Gen.iso19111.json.wms_invalid (α := α))
    let t'3 ← Rs.okOr ((Gen.iso19111.json.finite_integer (α := α)) (Num.floor ((longitude + (180.0 : α)) / (6.0 : α)))) ((fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) ())
    let zone_index := t'3
    let zone := zone_index + (1 : Int)
    if latitude ≥ (0.0 : α) then
      t'1 := (Gen.iso19111.model.Conversion.create_utm_north (α := α)) props zone
    else
      t'1 := (Gen.iso19111.model.Conversion.create_utm_south (α := α)) props zone
  | 42002 =>
    let northing := if latitude ≥ (0.0 : α) then (0.0 : α) else (10000000.0 : α)
    t'1 := (Gen.iso19111.model.Conversion.create_transverse_mercator (α := α)) props (0.0 : α) longitude (0.9996 : α) (500000.0 : α) northing
  | 42003 =>
    t'1 := (Gen.iso19111.model.Conversion.create_orthographic (α := α)) props latitude longitude (0.0 : α) (0.0 : α)
  | 42004 =>
    t'1 := (Gen.iso19111.model.Conversion.create_equidistant_cylindrical (α := α)) props latitude longitude (0.0 : α) (0.0 : α)
  | 42005 =>
    t'1 := (Gen.iso19111.model.Conversion.create_mollweide (α := α)) props longitude (0.0 : α) (0.0 : α)
  | _ =>
    throw (Gen.iso19111.json.wms_invalid (α := α))
  Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.iso19111.json.wms_invalid (α := α)) t'1

@[nospecialize] def Gen.iso19111.json.import_wms_auto {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← Rs.okOr (Rs.getStr text (5 : Int) (Rs.slen text)) ((fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) ())
  let body := t'1
  let parts := Rs.split body (Rs.pChar ',')
  let t'2 ← Rs.okOr (Rs.getO parts 0) ((fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) ())
  let t'3 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) t'2)
  let method := t'3
  let t'4 ← (Gen.iso19111.json.auto_arguments (α := α)) method parts
  let (unit_code, longitude, latitude) := t'4
  let t'5 ← (Gen.iso19111.json.auto_conversion (α := α)) method longitude latitude
  let conversion := t'5
  let t'6 ← (Gen.iso19111.json.auto_unit (α := α)) unit_code
  let crs := (Gen.iso19111.model.ProjectedCRS.create (α := α)) "unknown" (Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))) conversion ((Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) t'6)
  return Gen.iso19111.model.Crs.Projected crs

@[nospecialize] def Gen.iso19111.json.crs_from_ogc_auto {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  if ((Option.map (fun (prefix' : String) => Rs.eqIgnoreCase prefix' "AUTO:") (Rs.getStr text 0 (5 : Int))).getD false) = true then
    return (← Except.map some ((Gen.iso19111.json.import_wms_auto (α := α)) text))
  let some normalized := (Gen.iso19111.json.auto_from_urn (α := α)) text
    | return none
  Except.map some ((Gen.iso19111.json.import_wms_auto (α := α)) normalized)

@[nospecialize] def Gen.iso19111.json.read_id {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option Gen.iso19111.model.Identifier)) := do
  let some authority := (Gen.crs_text.Object.get (α := α) object "authority").bind (Gen.crs_text.Value.as_str (α := α))
    | return none
  let some code_value := Gen.crs_text.Object.get (α := α) object "code"
    | throw (Gen.iso19111.model.FactoryError.Invalid "PROJJSON id is missing \"code\"")
  let t'1 ← (Gen.iso19111.json.json_code (α := α)) code_value
  let code := t'1
  let version := (Gen.crs_text.Object.get (α := α) object "version").bind (Gen.iso19111.json.json_version (α := α))
  let code_space := (version.bind (fun (version'2 : String) => Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db authority version'2)).getD authority
  return some ((Gen.iso19111.model.Identifier.new (α := α)) code_space code)

@[nospecialize] def Gen.iso19111.json.read_name_id {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α)) := do
  let t'1 ← (Gen.iso19111.json.required_str (α := α)) object "name"
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) t'1
  let t'2 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
  match t'2.join with
  | some identifier =>
    identified := ({ identified with identifiers := identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  return identified

@[nospecialize] def Gen.iso19111.json.id_parts {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (String × String)) := do
  let some id' := (Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))
    | return ("", "")
  let t'1 ← (Gen.iso19111.json.read_id (α := α)) id' db
  match t'1 with
  | some identifier =>
    return (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)
  | none =>
    return ("", "")

@[nospecialize] def Gen.iso19111.json.read_parameter {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Parameter α)) := do
  let t'1 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) object "value").bind (Gen.crs_text.Value.as_f64 (α := α))) ((Gen.iso19111.json.invalid (α := α)) ("PROJJSON parameter " ++ (((Gen.crs_text.Object.get (α := α) object "name").bind (Gen.crs_text.Value.as_str (α := α))).getD "unknown") ++ " has no numeric value"))
  let value := t'1
  let t'2 ← (Gen.iso19111.json.id_parts (α := α)) object db
  let (code_space, code) := t'2
  let mut t'3 : (Gen.iso19111.model.ParameterValue α) := default
  match Gen.crs_text.Object.get (α := α) object "unit" with
  | some unit =>
    let t'4 ← (Gen.iso19111.json.read_unit_value (α := α)) unit
    t'3 := Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := t'4 } : (Gen.iso19111.model.Measure α))
  | _ =>
    match (Gen.iso19111.json.finite_integer (α := α)) value with
    | some integer =>
      t'3 := Gen.iso19111.model.ParameterValue.Integer integer
    | _ =>
      t'3 := Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := Gen.iso19111.model.UnitOfMeasure.unity (α := α) } : (Gen.iso19111.model.Measure α))
  let stored := t'3
  let t'5 ← (Gen.iso19111.json.required_str (α := α)) object "name"
  return ({ name := t'5, code_space := code_space, code := code, value := stored } : (Gen.iso19111.model.Parameter α))

@[nospecialize] def Gen.iso19111.json.read_datum_identified {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α)) := do
  let t'1 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let mut identified := t'1
  match (Gen.crs_text.Object.get (α := α) object "anchor").bind (Gen.crs_text.Value.as_str (α := α)) with
  | some anchor =>
    identified := ({ identified with anchor := some anchor } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  return identified

@[nospecialize] def Gen.iso19111.json.read_engineering_datum {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EngineeringDatum α)) := do
  let t'1 ← (Gen.iso19111.json.read_datum_identified (α := α)) object db
  return ({ identified := t'1 } : (Gen.iso19111.model.EngineeringDatum α))

@[nospecialize] def Gen.iso19111.json.read_engineering_crs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EngineeringCRS α)) := do
  let t'1 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'2 ← (Gen.iso19111.json.child_object (α := α)) object "datum"
  let t'3 ← (Gen.iso19111.json.read_engineering_datum (α := α)) t'2 db
  let t'4 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  return ({ identified := t'1, datum := t'3, coordinate_system := t'4 } : (Gen.iso19111.model.EngineeringCRS α))

@[nospecialize] def Gen.iso19111.json.read_ellipsoid {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Ellipsoid α)) := do
  let name := (Gen.iso19111.json.optional_name (α := α)) object
  let semi_major := ((Gen.crs_text.Object.get (α := α) object "semi_major_axis").bind (Gen.crs_text.Value.as_f64 (α := α))).getD (6378137.0 : α)
  let inverse := ((Gen.crs_text.Object.get (α := α) object "inverse_flattening").bind (Gen.crs_text.Value.as_f64 (α := α))).getD (0.0 : α)
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  let t'1 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
  match t'1.join with
  | some identifier =>
    identified := ({ identified with identifiers := identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  return ({ identified := identified, semi_major := (Gen.iso19111.model.Measure.length (α := α)) semi_major, inverse_flattening := some inverse, semi_minor := none, body := "" } : (Gen.iso19111.model.Ellipsoid α))

@[nospecialize] def Gen.iso19111.json.read_datum {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α)) := do
  let name := (Gen.iso19111.json.optional_name (α := α)) object
  let t'1 ← Rs.transposeO (Option.map (fun (ellipsoid : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_ellipsoid (α := α)) ellipsoid db) ((Gen.crs_text.Object.get (α := α) object "ellipsoid").bind (Gen.crs_text.Value.as_object (α := α))))
  let ellipsoid := t'1.getD (Gen.iso19111.model.Ellipsoid.wgs84 (α := α))
  let t'2 ← Rs.transposeO (Option.map (Gen.iso19111.json.read_meridian (α := α)) ((Gen.crs_text.Object.get (α := α) object "prime_meridian").bind (Gen.crs_text.Value.as_object (α := α))))
  let prime_meridian := t'2.getD (Gen.iso19111.model.PrimeMeridian.greenwich (α := α))
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  let t'3 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
  match t'3.join with
  | some identifier =>
    identified := ({ identified with identifiers := identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  match (Gen.crs_text.Object.get (α := α) object "temporal_extent").bind (Gen.crs_text.Value.as_object (α := α)) with
  | some extent =>
    identified := ({ identified with temporal_start := Option.map (fun (x__ : String) => x__) ((Gen.crs_text.Object.get (α := α) extent "start").bind (Gen.crs_text.Value.as_str (α := α))) } : (Gen.iso19111.model.Identified α))
    identified := ({ identified with temporal_end := Option.map (fun (x__ : String) => x__) ((Gen.crs_text.Object.get (α := α) extent "end").bind (Gen.crs_text.Value.as_str (α := α))) } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  return ({ identified := identified, ellipsoid := ellipsoid, prime_meridian := prime_meridian, frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))

@[nospecialize] def Gen.iso19111.json.read_ensemble {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α)) := do
  let t'1 ← (Gen.iso19111.json.required_str (α := α)) object "name"
  let name := t'1
  let t'2 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) object "members").bind (Gen.crs_text.Value.as_array (α := α))) (Gen.iso19111.model.FactoryError.Invalid "PROJJSON ensemble has no members")
  let members := t'2
  let mut frames : (Array (Gen.iso19111.model.Datum α)) := #[]
  for member in members do
    let some member'3 := Gen.crs_text.Value.as_object (α := α) member
      | continue
    let t'5 ← (Gen.iso19111.json.read_datum (α := α)) member'3 db
    frames := frames.push (Gen.iso19111.model.Datum.Geodetic t'5)
  let accuracy := ((Gen.crs_text.Object.get (α := α) object "accuracy").bind (Gen.crs_text.Value.as_f64 (α := α))).getD (0.0 : α)
  let t'6 ← (Gen.iso19111.model.DatumEnsemble.create (α := α)) name frames accuracy
  let mut ensemble := t'6
  let t'7 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
  match t'7.join with
  | some identifier =>
    ensemble := ({ ensemble with identified := ({ ensemble.identified with identifiers := ensemble.identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DatumEnsemble α))
  | _ =>
    pure ()
  return ensemble

@[nospecialize] def Gen.iso19111.json.read_geographic {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)) := do
  let name := (Gen.iso19111.json.optional_name (α := α)) object
  let mut t'1 : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) := default
  if (Gen.crs_text.Object.get (α := α) object "datum").isSome = true then
    let t'2 ← (Gen.iso19111.json.child_object (α := α)) object "datum"
    let t'3 ← (Gen.iso19111.json.read_datum (α := α)) t'2 db
    t'1 := (some t'3, none)
  else
    let t'4 ← (Gen.iso19111.json.child_object (α := α)) object "datum_ensemble"
    let ensemble := t'4
    let t'5 ← (Gen.iso19111.json.read_ensemble (α := α)) ensemble db
    t'1 := (none, some t'5)
  let (datum, ensemble) := t'1
  let t'6 ← Rs.transposeO (Option.map (Gen.iso19111.json.read_ellipsoidal_cs (α := α)) ((Gen.crs_text.Object.get (α := α) object "coordinate_system").bind (Gen.crs_text.Value.as_object (α := α))))
  let coordinate_system := t'6.getD ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  let t'7 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
  match t'7.join with
  | some identifier =>
    identified := ({ identified with identifiers := identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  return ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))

@[nospecialize] def Gen.iso19111.json.read_parametric_datum {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.ParametricDatum α)) := do
  let t'1 ← (Gen.iso19111.json.read_datum_identified (α := α)) object db
  return ({ identified := t'1 } : (Gen.iso19111.niche.ParametricDatum α))

@[nospecialize] def Gen.iso19111.json.read_parametric_crs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.ParametricCRS α)) := do
  let mut t'1 : (Gen.iso19111.niche.ParametricCS α) := default
  let t'2 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  match t'2 with
  | Gen.iso19111.model.CoordinateSystem.Parametric system =>
    t'1 := system
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON parametric CRS axis is not parametric")
  let system := t'1
  let t'3 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'4 ← (Gen.iso19111.json.child_object (α := α)) object "datum"
  let t'5 ← (Gen.iso19111.json.read_parametric_datum (α := α)) t'4 db
  return ({ identified := t'3, datum := t'5, coordinate_system := system } : (Gen.iso19111.niche.ParametricCRS α))

@[nospecialize] def Gen.iso19111.json.read_temporal_datum {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.TemporalDatum α)) := do
  let t'1 ← (Gen.iso19111.json.read_datum_identified (α := α)) object db
  return ({ identified := t'1, calendar := ((Gen.crs_text.Object.get (α := α) object "calendar").bind (Gen.crs_text.Value.as_str (α := α))).getD (Gen.iso19111.niche.PROLEPTIC_GREGORIAN (α := α) : String), origin := ((Gen.crs_text.Object.get (α := α) object "time_origin").bind (Gen.crs_text.Value.as_str (α := α))).getD "" } : (Gen.iso19111.niche.TemporalDatum α))

@[nospecialize] def Gen.iso19111.json.read_temporal_crs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.TemporalCRS α)) := do
  let mut t'1 : (Gen.iso19111.niche.TemporalCS α) := default
  let t'2 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  match t'2 with
  | Gen.iso19111.model.CoordinateSystem.Temporal system =>
    t'1 := system
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON temporal CRS axis is not temporal")
  let system := t'1
  let t'3 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'4 ← (Gen.iso19111.json.child_object (α := α)) object "datum"
  let t'5 ← (Gen.iso19111.json.read_temporal_datum (α := α)) t'4 db
  return ({ identified := t'3, datum := t'5, coordinate_system := system } : (Gen.iso19111.niche.TemporalCRS α))

@[nospecialize] def Gen.iso19111.json.read_vertical_frame {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalReferenceFrame α)) := do
  let t'1 ← (Gen.iso19111.json.read_datum_identified (α := α)) object db
  return ({ realization_method := none, identified := t'1, wkt1_type := "2005", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α))

@[nospecialize] def Gen.iso19111.json.read_vertical_crs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)) := do
  let mut t'1 : (Gen.iso19111.model.VerticalCS α) := default
  let t'2 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  match t'2 with
  | Gen.iso19111.model.CoordinateSystem.Vertical system =>
    t'1 := system
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON vertical CRS axis is not vertical")
  let system := t'1
  let t'3 ← Rs.transposeO (Option.map (fun (datum : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_vertical_frame (α := α)) datum db) ((Gen.crs_text.Object.get (α := α) object "datum").bind (Gen.crs_text.Value.as_object (α := α))))
  let datum := t'3
  let t'4 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  return ({ identified := t'4, datum := datum, ensemble := none, coordinate_system := system, geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

@[nospecialize] def Gen.iso19111.json.read_method {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.OperationMethod α) × Gen.iso19111.parammap.MethodMap)) := do
  let name := (Gen.crs_text.Object.get (α := α) object "name").bind (Gen.crs_text.Value.as_str (α := α))
  let t'1 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
  let identifier := t'1.join
  let code_number := identifier.bind (fun (identifier'2 : Gen.iso19111.model.Identifier) => (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.Identifier.code' (α := α) identifier'2)).toOption)
  let t'3 ← Rs.okOr ((code_number.bind (Gen.iso19111.parammap.method_by_code (α := α))).or (name.bind (Gen.iso19111.parammap.method_by_name (α := α)))) (Gen.iso19111.model.FactoryError.Invalid ("PROJJSON conversion method " ++ (name.getD "without a name") ++ " is not imported"))
  let mapped := t'3
  let (code_space, code) := match identifier with | some identifier'4 => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier'4, Gen.iso19111.model.Identifier.code' (α := α) identifier'4) | none => ("", "")
  let method_name := name.getD mapped.wkt2_name
  return ((Gen.iso19111.model.OperationMethod.named_code (α := α)) method_name code_space code, mapped)

@[nospecialize] def Gen.iso19111.json.read_parameters {α : Type} [Num α] (items : (Array (Gen.crs_text.Value α))) (method : Gen.iso19111.parammap.MethodMap) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Parameter α))) := do
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  for item in items do
    let t'1 ← Rs.okOr (Gen.crs_text.Value.as_object (α := α) item) (Gen.iso19111.model.FactoryError.Invalid "PROJJSON parameter is not an object")
    let object := t'1
    let name := (Gen.iso19111.json.optional_name (α := α)) object
    let t'2 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
    let identifier := t'2.join
    let t'3 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) object "value").bind (Gen.crs_text.Value.as_f64 (α := α))) (Gen.iso19111.model.FactoryError.Invalid ("PROJJSON parameter " ++ name ++ " has no value"))
    let value := t'3
    let mut t'4 : (Gen.iso19111.model.UnitOfMeasure α) := default
    match Gen.crs_text.Object.get (α := α) object "unit" with
    | some unit =>
      let t'5 ← (Gen.iso19111.json.read_unit_value (α := α)) unit
      t'4 := t'5
    | none =>
      let t'6 ← (Gen.iso19111.json.parameter_unit (α := α)) method name identifier
      t'4 := t'6
    let unit := t'4
    let (code_space, code) := match identifier with | some identifier'7 => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier'7, Gen.iso19111.model.Identifier.code' (α := α) identifier'7) | none => ("", "")
    parameters := parameters.push ({ name := name, code_space := code_space, code := code, value := Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Parameter α))
  return parameters

@[nospecialize] def Gen.iso19111.json.read_conversion {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let name := (Gen.iso19111.json.optional_name (α := α)) object
  let t'1 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) object "method").bind (Gen.crs_text.Value.as_object (α := α))) (Gen.iso19111.model.FactoryError.Invalid "PROJJSON conversion has no method")
  let method_object := t'1
  let t'2 ← (Gen.iso19111.json.read_method (α := α)) method_object db
  let (method, mapped) := t'2
  let t'3 ← Rs.transposeO (Option.map (fun (items : (Array (Gen.crs_text.Value α))) => (Gen.iso19111.json.read_parameters (α := α)) items mapped db) ((Gen.crs_text.Object.get (α := α) object "parameters").bind (Gen.crs_text.Value.as_array (α := α))))
  let parameters : (Array (Gen.iso19111.model.Parameter α)) := t'3.getD default
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  let t'4 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
  match t'4.join with
  | some identifier =>
    identified := Gen.iso19111.model.Identified.with_id (α := α) identified (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
  | _ =>
    pure ()
  return ({ source_epoch := none, target_epoch := none, identified := identified, method := method, parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))

@[nospecialize] def Gen.iso19111.json.read_projected {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let name := (Gen.iso19111.json.optional_name (α := α)) object
  let t'1 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) object "base_crs").bind (Gen.crs_text.Value.as_object (α := α))) (Gen.iso19111.model.FactoryError.Invalid "PROJJSON projected CRS has no base_crs")
  let base := t'1
  let base_kind := ((Gen.crs_text.Object.get (α := α) base "type").bind (Gen.crs_text.Value.as_str (α := α))).getD "GeographicCRS"
  if base_kind ≠ "GeographicCRS" then
    throw (Gen.iso19111.model.FactoryError.Invalid ("PROJJSON projected base CRS type " ++ base_kind ++ " is not imported"))
  let t'2 ← (Gen.iso19111.json.read_geographic (α := α)) base db
  let geographic := t'2
  let t'3 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) object "conversion").bind (Gen.crs_text.Value.as_object (α := α))) (Gen.iso19111.model.FactoryError.Invalid "PROJJSON projected CRS has no conversion")
  let conversion_object := t'3
  let t'4 ← (Gen.iso19111.json.read_conversion (α := α)) conversion_object db
  let conversion := t'4
  let t'5 ← Rs.transposeO (Option.map (Gen.iso19111.json.read_cartesian_cs (α := α)) ((Gen.crs_text.Object.get (α := α) object "coordinate_system").bind (Gen.crs_text.Value.as_object (α := α))))
  let coordinate_system := t'5.getD ((Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))
  let mut crs := (Gen.iso19111.model.ProjectedCRS.create (α := α)) name (Gen.iso19111.model.GeodeticCRS.Geographic geographic) conversion coordinate_system
  let t'6 ← Rs.transposeO (Option.map (fun (id' : (Gen.crs_text.Object α)) => (Gen.iso19111.json.read_id (α := α)) id' db) ((Gen.crs_text.Object.get (α := α) object "id").bind (Gen.crs_text.Value.as_object (α := α))))
  match t'6.join with
  | some identifier =>
    crs := Gen.iso19111.model.ProjectedCRS.with_identifier (α := α) crs (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
  | _ =>
    pure ()
  return Gen.iso19111.model.Crs.Projected crs

@[nospecialize] def Gen.iso19111.json.lenient_projected_json {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← Except.mapError (fun (error : String) => Gen.iso19111.model.FactoryError.Invalid ("PROJJSON: " ++ error)) ((Gen.crs_text.parse_json (α := α)) text)
  let value := t'1
  let t'2 ← Rs.okOr (Gen.crs_text.Value.as_object (α := α) value) (Gen.iso19111.model.FactoryError.Invalid "PROJJSON root is not an object")
  let object := t'2
  let t'3 ← (Gen.iso19111.json.required_str (α := α)) object "type"
  if t'3 ≠ "ProjectedCRS" then
    throw (Gen.iso19111.model.FactoryError.Invalid "PROJJSON type is not a projected CRS")
  (Gen.iso19111.json.read_projected (α := α)) object db

@[nospecialize] def Gen.iso19111.json.authority_object_name {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : String :=
  match object with | Gen.iso19111.factory.AuthorityObject.Crs crs => Gen.iso19111.model.Crs.name (α := α) crs | Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian => Gen.iso19111.model.PrimeMeridian.name (α := α) meridian | Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid => Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic frame) => Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical frame) => Gen.iso19111.model.VerticalReferenceFrame.name (α := α) frame | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering datum) => Gen.iso19111.model.EngineeringDatum.name (α := α) datum | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble => Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble | Gen.iso19111.factory.AuthorityObject.Operation operation => Gen.iso19111.model.CoordinateOperation.name (α := α) operation | Gen.iso19111.factory.AuthorityObject.Extent _ | Gen.iso19111.factory.AuthorityObject.Unit _ => ""

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.json.read_urn_object.Cycle (α : Type) [Num α] where
  iso19111_json_read_urn_object : ∀ {T' : Type} [Inhabited T'] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (version : String) (read : ((Gen.iso19111.factory.AuthorityFactory α) → (Except Gen.iso19111.model.FactoryError T'))), (Except Gen.iso19111.model.FactoryError T')

@[nospecialize] def Gen.iso19111.json.read_urn_object.once {α : Type} [Num α] {T' : Type} [Inhabited T'] (rec' : Unit → Gen.iso19111.json.read_urn_object.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (version : String) (read : ((Gen.iso19111.factory.AuthorityFactory α) → (Except Gen.iso19111.model.FactoryError T'))) : (Except Gen.iso19111.model.FactoryError T') := do
  let mut t'1 : Gen.iso19111.model.FactoryError := default
  match read ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) with
  | .ok object =>
    return object
  | .error error =>
    t'1 := error
  let error := t'1
  if version.isEmpty = true then
    for versioned in Gen.iso19111.factory.DatabaseContext.versioned_authorities_from_name (α := α) db authority do
      match (((rec' ()).iso19111_json_read_urn_object) db versioned "" read : (Except Gen.iso19111.model.FactoryError T')) with
      | .ok object =>
        return object
      | _ =>
        pure ()
    throw error
  match Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db authority version with
  | some versioned =>
    (((rec' ()).iso19111_json_read_urn_object) db versioned "" read : (Except Gen.iso19111.model.FactoryError T'))
  | none =>
    throw error

@[nospecialize] def Gen.iso19111.json.read_urn_object.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.json.read_urn_object.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_json_read_urn_object := fun db authority version read => default
    }
  | n + 1 => fun _ => {
      iso19111_json_read_urn_object := fun db authority version read => Gen.iso19111.json.read_urn_object.once (α := α) (Gen.iso19111.json.read_urn_object.deep (α := α) n) db authority version read
    }

@[nospecialize] def Gen.iso19111.json.read_urn_object {α : Type} [Num α] {T' : Type} [Inhabited T'] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (version : String) (read : ((Gen.iso19111.factory.AuthorityFactory α) → (Except Gen.iso19111.model.FactoryError T'))) : (Except Gen.iso19111.model.FactoryError T') :=
  Gen.iso19111.json.read_urn_object.once (α := α) (Gen.iso19111.json.read_urn_object.deep (α := α) Rs.loopFuel) db authority version read

@[nospecialize] def Gen.iso19111.json.wkt_object {α : Type} [Num α] (object : (Gen.iso19111.wkt_import.WktObject α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let mut t'1 : (Gen.iso19111.json.UserObject α) := default
  match object with
  | Gen.iso19111.wkt_import.WktObject.Crs crs =>
    t'1 := Gen.iso19111.json.UserObject.Crs crs
  | Gen.iso19111.wkt_import.WktObject.Ellipsoid ellipsoid =>
    t'1 := Gen.iso19111.json.UserObject.Ellipsoid ellipsoid
  | Gen.iso19111.wkt_import.WktObject.GeodeticDatum frame =>
    t'1 := Gen.iso19111.json.UserObject.GeodeticDatum frame
  | Gen.iso19111.wkt_import.WktObject.VerticalDatum frame =>
    t'1 := Gen.iso19111.json.UserObject.VerticalDatum frame
  | Gen.iso19111.wkt_import.WktObject.EngineeringDatum datum =>
    t'1 := Gen.iso19111.json.UserObject.EngineeringDatum datum
  | Gen.iso19111.wkt_import.WktObject.ParametricDatum datum =>
    t'1 := Gen.iso19111.json.UserObject.ParametricDatum datum
  | Gen.iso19111.wkt_import.WktObject.TemporalDatum datum =>
    t'1 := Gen.iso19111.json.UserObject.TemporalDatum datum
  | Gen.iso19111.wkt_import.WktObject.Ensemble ensemble =>
    t'1 := Gen.iso19111.json.UserObject.Ensemble ensemble
  | Gen.iso19111.wkt_import.WktObject.CoordinateMetadata metadata =>
    t'1 := Gen.iso19111.json.UserObject.CoordinateMetadata metadata
  | Gen.iso19111.wkt_import.WktObject.Conversion conversion =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion conversion)
  | Gen.iso19111.wkt_import.WktObject.Transformation transformation =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Transformation transformation)
  | Gen.iso19111.wkt_import.WktObject.Concatenated concatenated =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Concatenated concatenated)
  | Gen.iso19111.wkt_import.WktObject.Identifier _ | Gen.iso19111.wkt_import.WktObject.Unknown =>
    throw (Gen.iso19111.model.FactoryError.Invalid "WKT is not a CRS")
  return t'1

@[nospecialize] def Gen.iso19111.json.write_identifier {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (identifier : Gen.iso19111.model.Identifier) (db : (Gen.iso19111.factory.DatabaseContext α)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let (authority, version) := (Option.map (fun ((authority, version) : (String × String)) => (authority, some version)) (Gen.iso19111.factory.DatabaseContext.authority_and_version (α := α) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier))).getD (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, identifier.version)
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "authority"
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.string (α := α) writer authority
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "code"
  writer := t'8
  let t'10 := Gen.iso19111.json.write_code (α := α) writer (Gen.iso19111.model.Identifier.code' (α := α) identifier)
  writer := t'10
  match version with
  | some version'11 =>
    let t'14 := Gen.iso19111.json.Writer.key (α := α) writer "version"
    writer := t'14
    if (Rs.parseF version'11 : Except Unit α).toOption.isSome = true then
      let t'16 := Gen.iso19111.json.Writer.raw_token (α := α) writer version'11
      writer := t'16
    else
      let t'18 := Gen.iso19111.json.Writer.string (α := α) writer version'11
      writer := t'18
  | _ =>
    pure ()
  match identifier.authority_citation with
  | some citation =>
    let t'22 := Gen.iso19111.json.Writer.key (α := α) writer "authority_citation"
    writer := t'22
    let t'24 := Gen.iso19111.json.Writer.string (α := α) writer citation
    writer := t'24
  | _ =>
    pure ()
  match identifier.uri with
  | some uri =>
    let t'28 := Gen.iso19111.json.Writer.key (α := α) writer "uri"
    writer := t'28
    let t'30 := Gen.iso19111.json.Writer.string (α := α) writer uri
    writer := t'30
  | _ =>
    pure ()
  let t'33 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'33
  return writer

@[nospecialize] def Gen.iso19111.json.write_id {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (identifiers : (Array Gen.iso19111.model.Identifier)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let written := identifiers.filter (fun (identifier : Gen.iso19111.model.Identifier) => (!(Gen.iso19111.model.Identifier.code_space' (α := α) identifier).isEmpty) && (!(Gen.iso19111.model.Identifier.code' (α := α) identifier).isEmpty))
  let t'1 := written
  let part__2 := t'1
  if ((part__2.size = 0)) then
    pure ()
  else
    let part__3 := t'1
    if ((part__3.size = 1)) then
      let identifier := Rs.idx part__3 0
      let t'5 := Gen.iso19111.json.Writer.key (α := α) writer "id"
      writer := t'5
      let t'7 := Gen.iso19111.json.write_identifier (α := α) writer identifier db
      writer := t'7
    else
      match t'1 with
      | several =>
        let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "ids"
        writer := t'10
        let t'12 := Gen.iso19111.json.Writer.start_array (α := α) writer
        writer := t'12
        for identifier in several do
          let t'14 := Gen.iso19111.json.write_identifier (α := α) writer identifier db
          writer := t'14
        let t'16 := Gen.iso19111.json.Writer.end_array (α := α) writer
        writer := t'16
  return writer

@[nospecialize] def Gen.iso19111.json.write_id_if {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (place : Gen.iso19111.json.Place) (identifiers : (Array Gen.iso19111.model.Identifier)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  if place.id_out = true then
    let t'2 := Gen.iso19111.json.write_id (α := α) writer identifiers db
    writer := t'2
  return writer

@[nospecialize] def Gen.iso19111.json.write_base {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (identified : (Gen.iso19111.model.Identified α)) (place : Gen.iso19111.json.Place) (db : (Gen.iso19111.factory.DatabaseContext α)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.write_usage (α := α) writer identified.domains identified.vertical_extent place
  writer := t'2
  let t'4 := Gen.iso19111.json.write_id_if (α := α) writer place identified.identifiers db
  writer := t'4
  if ¬ (identified.remarks.isEmpty = true) then
    let t'6 := Gen.iso19111.json.Writer.key (α := α) writer "remarks"
    writer := t'6
    let t'8 := Gen.iso19111.json.Writer.string (α := α) writer identified.remarks
    writer := t'8
  return writer

@[nospecialize] def Gen.iso19111.json.write_conversion_members {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (conversion : (Gen.iso19111.model.Conversion α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.Conversion.name (α := α) conversion)
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "method"
  writer := t'4
  let method := if conversion.inverted = true then (Gen.iso19111.model.OperationMethod.inverse_of (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) else (Gen.iso19111.model.Conversion.method' (α := α) conversion)
  let t'6 := Gen.iso19111.json.write_method (α := α) writer method
  writer := t'6
  let parameters := Gen.iso19111.model.Conversion.parameters' (α := α) conversion
  let interpolation := (Gen.iso19111.json.interpolation_parameter (α := α)) conversion
  let proj_based := (Gen.iso19111.model.OperationMethod.proj_based_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)).isSome
  if ((¬ (parameters.isEmpty = true)) ∨ (interpolation.isSome = true)) ∨ (proj_based = true) then
    let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "parameters"
    writer := t'8
    let t'10 := Gen.iso19111.json.Writer.start_array (α := α) writer
    writer := t'10
    for parameter in parameters do
      let t'12 := Gen.iso19111.json.write_parameter (α := α) writer parameter place.chain
      writer := t'12
    match interpolation with
    | some parameter =>
      let t'15 := Gen.iso19111.json.write_parameter (α := α) writer parameter place.chain
      writer := t'15
    | _ =>
      pure ()
    let t'18 := Gen.iso19111.json.Writer.end_array (α := α) writer
    writer := t'18
  let t'20 := Gen.iso19111.json.write_id_if (α := α) writer place (Gen.iso19111.model.Conversion.identifiers (α := α) conversion) db
  writer := t'20
  return writer

@[nospecialize] def Gen.iso19111.json.write_conversion {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (conversion : (Gen.iso19111.model.Conversion α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.write_conversion_members (α := α) writer conversion db place
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_deriving_conversion {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (conversion : (Gen.iso19111.model.Conversion α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "conversion"
  writer := t'2
  let conversion_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.Conversion.identifiers (α := α) conversion)) Gen.iso19111.json.Allow.Plain
  let t'5 := Gen.iso19111.json.write_conversion (α := α) writer conversion db conversion_place
  match t'5 with
  | .ok t'4 =>
    writer := t'4
  | .error _ => pure ()
  Except.map (fun _ => ()) t'5
  return writer

@[nospecialize] def Gen.iso19111.json.write_cs {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (system : (Gen.iso19111.json.SystemParts α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let place := (Gen.iso19111.json.Place.inside (α := α)) parent ((Gen.iso19111.json.ident (α := α)) system.identifiers) Gen.iso19111.json.Allow.Plain
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "subtype"
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.string (α := α) writer system.subtype
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "axis"
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.start_array (α := α) writer
  writer := t'10
  for axis in system.axes do
    let t'12 := Gen.iso19111.json.write_axis (α := α) writer axis place.chain
    writer := t'12
  let t'14 := Gen.iso19111.json.Writer.end_array (α := α) writer
  writer := t'14
  let t'16 := Gen.iso19111.json.write_id_if (α := α) writer place system.identifiers db
  writer := t'16
  let t'18 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'18
  return writer

@[nospecialize] def Gen.iso19111.json.write_system {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (system : (Gen.iso19111.model.CoordinateSystem α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let owned := Gen.iso19111.model.CoordinateSystem.axes (α := α) system
  let t'3 := Gen.iso19111.json.write_cs (α := α) writer ({ subtype := Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) system, axes := owned, identifiers := Gen.iso19111.model.CoordinateSystem.identifiers (α := α) system } : (Gen.iso19111.json.SystemParts α)) db parent
  match t'3 with
  | .ok t'2 =>
    writer := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return writer

@[nospecialize] def Gen.iso19111.json.write_ellipsoid_members {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid)
  writer := t'2
  let sphere := Gen.iso19111.model.Ellipsoid.is_sphere (α := α) ellipsoid
  let major_key := if sphere = true then "radius" else "semi_major_axis"
  let t'4 := Gen.iso19111.json.write_length (α := α) writer major_key (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid) place
  writer := t'4
  if ¬ (sphere = true) then
    match Gen.iso19111.model.Ellipsoid.declared_inverse_flattening (α := α) ellipsoid with
    | some inverse_flattening =>
      let t'7 := Gen.iso19111.json.Writer.key (α := α) writer "inverse_flattening"
      writer := t'7
      let t'9 := Gen.iso19111.json.Writer.number (α := α) writer inverse_flattening
      writer := t'9
    | _ =>
      match Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) ellipsoid with
      | some minor =>
        let t'13 := Gen.iso19111.json.write_length (α := α) writer "semi_minor_axis" minor place
        writer := t'13
      | _ =>
        pure ()
  let t'16 := Gen.iso19111.json.write_id_if (α := α) writer place (Gen.iso19111.model.Ellipsoid.identifiers (α := α) ellipsoid) db
  writer := t'16
  return writer

@[nospecialize] def Gen.iso19111.json.write_ellipsoid {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.write_ellipsoid_members (α := α) writer ellipsoid db place
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_meridian_members {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (meridian : (Gen.iso19111.model.PrimeMeridian α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "name"
  writer := t'2
  if meridian.identified.name.isEmpty = true then
    let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "Greenwich"
    writer := t'4
  else
    let t'6 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.PrimeMeridian.name (α := α) meridian)
    writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "longitude"
  writer := t'8
  let t'10 := Gen.iso19111.json.write_angle (α := α) writer (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) meridian) place
  writer := t'10
  let t'12 := Gen.iso19111.json.write_id_if (α := α) writer place (Gen.iso19111.model.PrimeMeridian.identifiers (α := α) meridian) db
  writer := t'12
  return writer

@[nospecialize] def Gen.iso19111.json.write_meridian {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (meridian : (Gen.iso19111.model.PrimeMeridian α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.write_meridian_members (α := α) writer meridian db place
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_datum_fields {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let dynamic := (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) datum).isSome
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer (if dynamic = true then "DynamicGeodeticReferenceFrame" else "GeodeticReferenceFrame")
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum)
  writer := t'6
  let t'8 ← Gen.iso19111.json.write_anchor (α := α) writer (Gen.iso19111.model.GeodeticReferenceFrame.anchor (α := α) datum) (Gen.iso19111.model.GeodeticReferenceFrame.anchor_epoch (α := α) datum)
  writer := t'8
  match Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) datum with
  | some epoch =>
    let t'11 := Gen.iso19111.json.Writer.key (α := α) writer "frame_reference_epoch"
    writer := t'11
    let t'13 := Gen.iso19111.json.Writer.number (α := α) writer epoch
    writer := t'13
  | _ =>
    pure ()
  let t'16 := Gen.iso19111.json.Writer.key (α := α) writer "ellipsoid"
  writer := t'16
  let ellipsoid := Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum
  let ellipsoid_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.Ellipsoid.identifiers (α := α) ellipsoid)) Gen.iso19111.json.Allow.Plain
  let t'18 := Gen.iso19111.json.write_ellipsoid (α := α) writer ellipsoid db ellipsoid_place
  writer := t'18
  let meridian := Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) datum
  if (Gen.iso19111.model.PrimeMeridian.name (α := α) meridian) ≠ "Greenwich" then
    let t'20 := Gen.iso19111.json.Writer.key (α := α) writer "prime_meridian"
    writer := t'20
    let meridian_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.PrimeMeridian.identifiers (α := α) meridian)) Gen.iso19111.json.Allow.Plain
    let t'22 := Gen.iso19111.json.write_meridian (α := α) writer meridian db meridian_place
    writer := t'22
  let t'24 := Gen.iso19111.json.write_temporal_extent (α := α) writer datum.identified.temporal_start datum.identified.temporal_end
  writer := t'24
  let t'26 := Gen.iso19111.json.write_base (α := α) writer datum.identified place db
  writer := t'26
  return writer

@[nospecialize] def Gen.iso19111.json.write_datum {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 ← Gen.iso19111.json.write_datum_fields (α := α) writer datum db place
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_ensemble_members {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let chain := (Gen.iso19111.json.chain_of (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble))
  let t'2 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "members"
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.start_array (α := α) writer
  writer := t'6
  for member in Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble do
    let t'8 := Gen.iso19111.json.Writer.start_object (α := α) writer
    writer := t'8
    let mut t'9 : (String × (Array Gen.iso19111.model.Identifier)) := default
    match member with
    | Gen.iso19111.model.Datum.Geodetic frame =>
      t'9 := (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame, Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame)
    | Gen.iso19111.model.Datum.Vertical frame =>
      t'9 := (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) frame, Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) frame)
    | _ =>
      throw (Gen.iso19111.model.FactoryError.Format "PROJJSON export of this datum ensemble member is not built")
    let (name, identifiers) := t'9
    let t'14 := Gen.iso19111.json.write_name (α := α) writer name
    writer := t'14
    let t'16 := Gen.iso19111.json.write_id (α := α) writer identifiers db
    writer := t'16
    let t'18 := Gen.iso19111.json.Writer.end_object (α := α) writer
    writer := t'18
  let t'20 := Gen.iso19111.json.Writer.end_array (α := α) writer
  writer := t'20
  match Rs.getO (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble) 0 with
  | some (Gen.iso19111.model.Datum.Geodetic first) =>
    let t'23 := Gen.iso19111.json.Writer.key (α := α) writer "ellipsoid"
    writer := t'23
    let ellipsoid := Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) first
    let ellipsoid_place := (Gen.iso19111.json.Place.inside (α := α)) chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.Ellipsoid.identifiers (α := α) ellipsoid)) Gen.iso19111.json.Allow.Plain
    let t'25 := Gen.iso19111.json.write_ellipsoid (α := α) writer ellipsoid db ellipsoid_place
    writer := t'25
  | _ =>
    pure ()
  let t'28 := Gen.iso19111.json.Writer.key (α := α) writer "accuracy"
  writer := t'28
  match ensemble.accuracy_text with
  | some text =>
    let t'31 := Gen.iso19111.json.Writer.string (α := α) writer text
    writer := t'31
  | none =>
    let t'34 := Gen.iso19111.json.Writer.string (α := α) writer ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.DatumEnsemble.positional_accuracy (α := α) ensemble) (15 : Int))
    writer := t'34
  let t'36 := Gen.iso19111.json.write_id (α := α) writer (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble) db
  writer := t'36
  return writer

@[nospecialize] def Gen.iso19111.json.write_ensemble {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 ← Gen.iso19111.json.write_ensemble_members (α := α) writer ensemble db
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_datum_or_ensemble {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  match datum with
  | some datum'1 =>
    let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "datum"
    writer := t'4
    let datum_place := (Gen.iso19111.json.Place.inside (α := α)) parent ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum'1)) Gen.iso19111.json.Allow.Plain
    let t'6 ← Gen.iso19111.json.write_datum (α := α) writer datum'1 db datum_place
    writer := t'6
  | _ =>
    match ensemble with
    | some ensemble'8 =>
      let t'11 := Gen.iso19111.json.Writer.key (α := α) writer "datum_ensemble"
      writer := t'11
      let t'13 ← Gen.iso19111.json.write_ensemble (α := α) writer ensemble'8 db
      writer := t'13
    | _ =>
      pure ()
  return writer

@[nospecialize] def Gen.iso19111.json.write_geocentric {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.GeocentricCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "GeodeticCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.GeocentricCRS.name (α := α) crs)
  writer := t'6
  let t'8 ← Gen.iso19111.json.write_datum_or_ensemble (α := α) writer (Gen.iso19111.model.GeocentricCRS.datum' (α := α) crs) crs.ensemble db place.chain
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'10
  let t'12 ← Gen.iso19111.json.write_cs (α := α) writer ({ subtype := "Cartesian", axes := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.GeocentricCRS.coordinate_system' (α := α) crs), identifiers := (Gen.iso19111.model.GeocentricCRS.coordinate_system' (α := α) crs).identified.identifiers } : (Gen.iso19111.json.SystemParts α)) db place.chain
  writer := t'12
  let t'14 := Gen.iso19111.json.write_deformation_models (α := α) writer ((Gen.iso19111.json.dynamic_model (α := α)) (Gen.iso19111.model.GeocentricCRS.datum' (α := α) crs))
  writer := t'14
  let t'16 := Gen.iso19111.json.write_base (α := α) writer crs.identified place db
  writer := t'16
  return writer

@[nospecialize] def Gen.iso19111.json.write_geographic {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.GeographicCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "GeographicCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.GeographicCRS.name (α := α) crs)
  writer := t'6
  let t'8 ← Gen.iso19111.json.write_datum_or_ensemble (α := α) writer (Gen.iso19111.model.GeographicCRS.datum' (α := α) crs) (Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs) db place.chain
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'10
  let t'12 ← Gen.iso19111.json.write_cs (α := α) writer ({ subtype := "ellipsoidal", axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs), identifiers := (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs).identified.identifiers } : (Gen.iso19111.json.SystemParts α)) db place.chain
  writer := t'12
  let t'14 := Gen.iso19111.json.write_deformation_models (α := α) writer ((Gen.iso19111.json.dynamic_model (α := α)) (Gen.iso19111.model.GeographicCRS.datum' (α := α) crs))
  writer := t'14
  let t'16 := Gen.iso19111.json.write_base (α := α) writer crs.identified place db
  writer := t'16
  return writer

@[nospecialize] def Gen.iso19111.json.write_projected {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.ProjectedCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "ProjectedCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.ProjectedCRS.name (α := α) crs)
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "base_crs"
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'10
  match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs with
  | Gen.iso19111.model.GeodeticCRS.Geographic base =>
    let base_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.GeographicCRS.identifiers (α := α) base)) Gen.iso19111.json.Allow.Asked
    let t'13 ← Gen.iso19111.json.write_geographic (α := α) writer base db base_place
    writer := t'13
  | Gen.iso19111.model.GeodeticCRS.Geocentric base =>
    let base_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.GeocentricCRS.identifiers (α := α) base)) Gen.iso19111.json.Allow.Asked
    let t'16 ← Gen.iso19111.json.write_geocentric (α := α) writer base db base_place
    writer := t'16
  | Gen.iso19111.model.GeodeticCRS.Spherical _ =>
    throw (Gen.iso19111.model.FactoryError.Format "PROJJSON export of a spherical base CRS is not built")
  let t'19 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'19
  let t'21 := Gen.iso19111.json.Writer.key (α := α) writer "conversion"
  writer := t'21
  let conversion := Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) crs
  let conversion_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.Conversion.identifiers (α := α) conversion)) Gen.iso19111.json.Allow.Plain
  let t'23 ← Gen.iso19111.json.write_conversion (α := α) writer conversion db conversion_place
  writer := t'23
  let t'25 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'25
  let t'27 ← Gen.iso19111.json.write_cs (α := α) writer ({ subtype := "Cartesian", axes := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs), identifiers := (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs).identified.identifiers } : (Gen.iso19111.json.SystemParts α)) db place.chain
  writer := t'27
  let t'29 := Gen.iso19111.json.write_base (α := α) writer crs.identified place db
  writer := t'29
  return writer

@[nospecialize] def Gen.iso19111.json.write_derived_projected {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "DerivedProjectedCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.DerivedProjectedCRS.name (α := α) crs)
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "base_crs"
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'10
  let base := Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) crs
  let base_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) base)) Gen.iso19111.json.Allow.Asked
  let t'12 ← Gen.iso19111.json.write_projected (α := α) writer base db base_place
  writer := t'12
  let t'14 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'14
  let t'16 ← Gen.iso19111.json.write_deriving_conversion (α := α) writer (Gen.iso19111.model.DerivedProjectedCRS.deriving_conversion (α := α) crs) db place
  writer := t'16
  let t'18 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'18
  let t'20 ← Gen.iso19111.json.write_system (α := α) writer (Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) crs) db place.chain
  writer := t'20
  let t'22 := Gen.iso19111.json.write_usage (α := α) writer crs.identified.domains none place
  writer := t'22
  let t'24 := Gen.iso19111.json.write_id_if (α := α) writer place crs.identified.identifiers db
  writer := t'24
  return writer

@[nospecialize] def Gen.iso19111.json.write_plain_datum_fields {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (datum : Gen.iso19111.json.PlainDatum) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  match datum.type_name with
  | some type_name =>
    let t'3 := Gen.iso19111.json.Writer.key (α := α) writer "type"
    writer := t'3
    let t'5 := Gen.iso19111.json.Writer.string (α := α) writer type_name
    writer := t'5
  | _ =>
    pure ()
  let t'8 := Gen.iso19111.json.write_name (α := α) writer datum.name
  writer := t'8
  match datum.calendar.filter (fun (text : String) => !text.isEmpty) with
  | some calendar =>
    let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "calendar"
    writer := t'10
    let t'12 := Gen.iso19111.json.Writer.string (α := α) writer calendar
    writer := t'12
  | _ =>
    pure ()
  match datum.origin.filter (fun (text : String) => !text.isEmpty) with
  | some origin =>
    let t'14 := Gen.iso19111.json.Writer.key (α := α) writer "time_origin"
    writer := t'14
    let t'16 := Gen.iso19111.json.Writer.string (α := α) writer origin
    writer := t'16
  | _ =>
    pure ()
  let t'18 ← Gen.iso19111.json.write_anchor (α := α) writer datum.anchor none
  writer := t'18
  let t'20 := Gen.iso19111.json.write_id_if (α := α) writer place datum.identifiers db
  writer := t'20
  return writer

@[nospecialize] def Gen.iso19111.json.write_plain_datum_object {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (datum : Gen.iso19111.json.PlainDatum) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 ← Gen.iso19111.json.write_plain_datum_fields (α := α) writer datum db place
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_engineering {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.EngineeringCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "EngineeringCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.EngineeringCRS.name (α := α) crs)
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "datum"
  writer := t'8
  let datum := Gen.iso19111.model.EngineeringCRS.datum' (α := α) crs
  let t'10 ← Gen.iso19111.json.write_plain_datum_object (α := α) writer ({ type_name := none, name := Gen.iso19111.model.EngineeringDatum.name (α := α) datum, calendar := none, origin := none, anchor := Gen.iso19111.model.EngineeringDatum.anchor_definition (α := α) datum, identifiers := Gen.iso19111.model.EngineeringDatum.identifiers (α := α) datum } : Gen.iso19111.json.PlainDatum) db ((Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.EngineeringDatum.identifiers (α := α) datum)) Gen.iso19111.json.Allow.Plain)
  writer := t'10
  let t'12 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'12
  let t'14 ← Gen.iso19111.json.write_system (α := α) writer (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) crs) db place.chain
  writer := t'14
  let t'16 := Gen.iso19111.json.write_usage (α := α) writer (Gen.iso19111.model.EngineeringCRS.domains (α := α) crs) none place
  writer := t'16
  let t'18 := Gen.iso19111.json.write_id_if (α := α) writer place (Gen.iso19111.model.EngineeringCRS.identifiers (α := α) crs) db
  writer := t'18
  return writer

@[nospecialize] def Gen.iso19111.json.write_parametric {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.niche.ParametricCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "ParametricCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.niche.ParametricCRS.name (α := α) crs)
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "datum"
  writer := t'8
  let datum := Gen.iso19111.niche.ParametricCRS.datum' (α := α) crs
  let t'10 ← Gen.iso19111.json.write_plain_datum_object (α := α) writer ({ type_name := none, name := Gen.iso19111.niche.ParametricDatum.name (α := α) datum, calendar := none, origin := none, anchor := Gen.iso19111.niche.ParametricDatum.anchor_definition (α := α) datum, identifiers := Gen.iso19111.niche.ParametricDatum.identifiers (α := α) datum } : Gen.iso19111.json.PlainDatum) db ((Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.niche.ParametricDatum.identifiers (α := α) datum)) Gen.iso19111.json.Allow.Plain)
  writer := t'10
  let t'12 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'12
  let t'14 ← Gen.iso19111.json.write_cs (α := α) writer ({ subtype := "parametric", axes := #[Gen.iso19111.niche.ParametricCS.axis' (α := α) (Gen.iso19111.niche.ParametricCRS.coordinate_system' (α := α) crs)], identifiers := (Gen.iso19111.niche.ParametricCRS.coordinate_system' (α := α) crs).identified.identifiers } : (Gen.iso19111.json.SystemParts α)) db place.chain
  writer := t'14
  let t'16 := Gen.iso19111.json.write_usage (α := α) writer (Gen.iso19111.niche.ParametricCRS.domains (α := α) crs) none place
  writer := t'16
  let t'18 := Gen.iso19111.json.write_id_if (α := α) writer place (Gen.iso19111.niche.ParametricCRS.identifiers (α := α) crs) db
  writer := t'18
  return writer

@[nospecialize] def Gen.iso19111.json.write_spherical {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.SphericalGeodeticCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "GeodeticCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer crs.identified.name
  writer := t'6
  let t'8 ← Gen.iso19111.json.write_datum_or_ensemble (α := α) writer crs.datum crs.ensemble db place.chain
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'10
  let t'12 ← Gen.iso19111.json.write_cs (α := α) writer ({ subtype := "spherical", axes := crs.coordinate_system.axes, identifiers := crs.coordinate_system.identified.identifiers } : (Gen.iso19111.json.SystemParts α)) db place.chain
  writer := t'12
  let t'14 := Gen.iso19111.json.write_deformation_models (α := α) writer ((Gen.iso19111.json.dynamic_model (α := α)) crs.datum)
  writer := t'14
  let t'16 := Gen.iso19111.json.write_base (α := α) writer crs.identified place db
  writer := t'16
  return writer

@[nospecialize] def Gen.iso19111.json.write_temporal {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.niche.TemporalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "TemporalCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.niche.TemporalCRS.name (α := α) crs)
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "datum"
  writer := t'8
  let datum := Gen.iso19111.niche.TemporalCRS.datum' (α := α) crs
  let t'10 ← Gen.iso19111.json.write_plain_datum_object (α := α) writer ({ type_name := none, name := Gen.iso19111.niche.TemporalDatum.name (α := α) datum, calendar := some (Gen.iso19111.niche.TemporalDatum.calendar' (α := α) datum), origin := some (Gen.iso19111.niche.TemporalDatum.temporal_origin (α := α) datum), anchor := none, identifiers := Gen.iso19111.niche.TemporalDatum.identifiers (α := α) datum } : Gen.iso19111.json.PlainDatum) db ((Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.niche.TemporalDatum.identifiers (α := α) datum)) Gen.iso19111.json.Allow.Plain)
  writer := t'10
  let t'12 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'12
  let subtype := match Gen.iso19111.niche.TemporalCS.kind' (α := α) (Gen.iso19111.niche.TemporalCRS.coordinate_system' (α := α) crs) with | Gen.iso19111.niche.TemporalCsKind.DateTime => "TemporalDateTime" | Gen.iso19111.niche.TemporalCsKind.Count => "TemporalCount" | Gen.iso19111.niche.TemporalCsKind.Measure => "TemporalMeasure"
  let t'14 ← Gen.iso19111.json.write_cs (α := α) writer ({ subtype := subtype, axes := #[Gen.iso19111.niche.TemporalCS.axis' (α := α) (Gen.iso19111.niche.TemporalCRS.coordinate_system' (α := α) crs)], identifiers := (Gen.iso19111.niche.TemporalCRS.coordinate_system' (α := α) crs).identified.identifiers } : (Gen.iso19111.json.SystemParts α)) db place.chain
  writer := t'14
  let t'16 := Gen.iso19111.json.write_usage (α := α) writer (Gen.iso19111.niche.TemporalCRS.domains (α := α) crs) none place
  writer := t'16
  let t'18 := Gen.iso19111.json.write_id_if (α := α) writer place (Gen.iso19111.niche.TemporalCRS.identifiers (α := α) crs) db
  writer := t'18
  return writer

@[nospecialize] def Gen.iso19111.json.write_vertical_datum_members {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let dynamic := (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) datum).isSome
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer (if dynamic = true then "DynamicVerticalReferenceFrame" else "VerticalReferenceFrame")
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) datum)
  writer := t'6
  let t'8 ← Gen.iso19111.json.write_anchor (α := α) writer (Gen.iso19111.model.VerticalReferenceFrame.anchor (α := α) datum) (Gen.iso19111.model.VerticalReferenceFrame.anchor_epoch (α := α) datum)
  writer := t'8
  match Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) datum with
  | some epoch =>
    let t'11 := Gen.iso19111.json.Writer.key (α := α) writer "frame_reference_epoch"
    writer := t'11
    let t'13 := Gen.iso19111.json.Writer.number (α := α) writer epoch
    writer := t'13
  | _ =>
    pure ()
  let t'16 := Gen.iso19111.json.write_base (α := α) writer datum.identified place db
  writer := t'16
  return writer

@[nospecialize] def Gen.iso19111.json.write_vertical_datum {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 ← Gen.iso19111.json.write_vertical_datum_members (α := α) writer datum db place
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.export_plain {α : Type} [Num α] (format : Gen.iso19111.json.JsonFormat) (datum : Gen.iso19111.json.PlainDatum) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) := do
  if True then
    let mut writer_c := (Gen.iso19111.json.Writer.new (α := α)) format
    let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
    writer_c := t'2
    if ¬ (format.schema.isEmpty = true) then
      let t'4 := Gen.iso19111.json.Writer.key (α := α) writer_c "$schema"
      writer_c := t'4
      let t'6 := Gen.iso19111.json.Writer.string (α := α) writer_c format.schema
      writer_c := t'6
    let t'8 ← Gen.iso19111.json.write_plain_datum_fields (α := α) writer_c datum db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) datum.identifiers))
    writer_c := t'8
    let t'10 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
    writer_c := t'10
    return Gen.iso19111.json.Writer.finish (α := α) writer_c
  else
    throw default

end ProjModel
