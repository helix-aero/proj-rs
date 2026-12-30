-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json_read.s04
import ProjModel.Gen.iso19111.json_read.s05
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json.read_datum {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α)) := do
  let name := (Gen.iso19111.json.optional_name (α := α)) object
  let t'1 ← Rs.transposeO (Option.map (fun (ellipsoid : (Gen.crs_text.Object α)) => (Gen.iso19111.json_read.read_ellipsoid_object (α := α)) ellipsoid db) ((Gen.crs_text.Object.get (α := α) object "ellipsoid").bind (Gen.crs_text.Value.as_object (α := α))))
  let ellipsoid := t'1.getD (Gen.iso19111.model.Ellipsoid.wgs84 (α := α))
  let t'2 ← Rs.transposeO (Option.map (fun (meridian : (Gen.crs_text.Object α)) => (Gen.iso19111.json_read.read_prime_meridian_object (α := α)) meridian db) ((Gen.crs_text.Object.get (α := α) object "prime_meridian").bind (Gen.crs_text.Value.as_object (α := α))))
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

end ProjModel
