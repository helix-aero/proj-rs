-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.proj_grid_substitution.s04
import ProjModel.Gen.iso19111.projstring.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.factory.AuthorityFactory.with_proj_grid_names {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (grids : Gen.iso19111.factory.AlternativeGridNames) (build : (Gen.iso19111.factory.AlternativeGridNames → (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  if grids ≠ Gen.iso19111.factory.AlternativeGridNames.Proj then
    return (← build grids)
  let t'1 ← build Gen.iso19111.factory.AlternativeGridNames.Official
  let official := t'1
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := official
    | return (← build Gen.iso19111.factory.AlternativeGridNames.Proj)
  let t'2 ← (Gen.iso19111.proj_grid_substitution.substitute_proj_alternative_grid_names (α := α)) transformation self.db
  match t'2 with
  | some replacement =>
    return Gen.iso19111.model.CoordinateOperation.Transformation replacement
  | none =>
    return official

def Gen.iso19111.factory.pivot_leg {α : Type} [Num α] (from' : (Gen.iso19111.model.Crs α)) (to : (Gen.iso19111.model.Crs α)) : (Option (Option (Gen.iso19111.model.CoordinateOperation α))) :=
  match ((Gen.iso19111.factory.geographic_of (α := α)) from', (Gen.iso19111.factory.geographic_of (α := α)) to) with | (some left, some right) => (if ((Gen.iso19111.geodetic_ops.axis_reversal_between (α := α)) left right) = true then (Option.map some ((Gen.iso19111.geodetic_ops.axis_order_change (α := α)) from' to left right).toOption) else (some none)) | (none, none) => some none | (some _, none) | (none, some _) => Option.map (fun (operation : (Gen.iso19111.model.Conversion α)) => some (Gen.iso19111.model.CoordinateOperation.Conversion operation)) ((Gen.iso19111.factory.geographic_geocentric (α := α)) from' to)

def Gen.iso19111.factory.AuthorityObject.export_to_json_with {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 ← (Gen.iso19111.json.user_object_of (α := α)) self
  Gen.iso19111.json.UserObject.export_to_json (α := α) t'1 db format

def Gen.iso19111.factory.CoordinateOperationFactory.create_operation_proj_string {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError String) :=
  (Gen.iso19111.projstring.operation_proj_string (α := α)) source target

def Gen.iso19111.factory.DatabaseContext.geodetic_reference_frame {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (parts : (Gen.iso19111.factory.GeodeticComponents α)) : (Gen.iso19111.model.GeodeticReferenceFrame α) := Id.run do
  let angular := (Gen.iso19111.factory.angular_unit (α := α)) parts.angular_unit_name parts.angular_unit_to_radian
  let ellipsoid_name := parts.ellipsoid_name.getD "unnamed"
  let mut ellipsoid := if Num.eq parts.inverse_flattening (0.0 : α) then ((Gen.iso19111.model.Ellipsoid.create_two_axis (α := α)) ellipsoid_name parts.semi_major_metre parts.semi_major_metre) else ((Gen.iso19111.model.Ellipsoid.create_flattened_sphere (α := α)) ellipsoid_name parts.semi_major_metre parts.inverse_flattening)
  ellipsoid := ({ ellipsoid with body := (Gen.iso19111.projstring.guess_body_in (α := α)) parts.semi_major_metre (some self) } : (Gen.iso19111.model.Ellipsoid α))
  let meridian_name : String := (let t'1 := parts.prime_meridian_name; match t'1 with | some name => name | none => (if ((Num.eq parts.prime_meridian_offset (0.0 : α)) ∧ (ellipsoid.body = "Earth")) then "Greenwich" else (match t'1 with | none => (if (Num.eq parts.prime_meridian_offset (0.0 : α)) then "Reference meridian" else (match t'1 with | none => "unnamed" | _ => default)) | _ => (match t'1 with | none => "unnamed" | _ => default))) | _ => (match t'1 with | none => (if (Num.eq parts.prime_meridian_offset (0.0 : α)) then "Reference meridian" else (match t'1 with | none => "unnamed" | _ => default)) | _ => (match t'1 with | none => "unnamed" | _ => default)))
  return (Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) (Gen.iso19111.factory.DatabaseContext.wkt1_datum_name (α := α) self parts.datum_name) ellipsoid ({ identified := (Gen.iso19111.model.Identified.named (α := α)) meridian_name, longitude := ({ value := parts.prime_meridian_offset, unit := angular } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.PrimeMeridian α))

def Gen.iso19111.factory.DatabaseContext.create_geocentric_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (parts : (Gen.iso19111.factory.GeodeticComponents α)) (linear_unit_name : (Option String)) (linear_unit_to_metre : α) : (Gen.iso19111.model.GeodeticCRS α) := Id.run do
  let (name, deprecated) := (Gen.iso19111.factory.object_name (α := α)) parts.crs_name
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  identified := ({ identified with deprecated := deprecated } : (Gen.iso19111.model.Identified α))
  return Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := identified, datum := some (Gen.iso19111.factory.DatabaseContext.geodetic_reference_frame (α := α) self parts), ensemble := none, coordinate_system := (Gen.iso19111.model.CartesianCS.create_geocentric (α := α)) ((Gen.iso19111.factory.linear_unit (α := α)) linear_unit_name linear_unit_to_metre) } : (Gen.iso19111.model.GeocentricCRS α))

def Gen.iso19111.factory.DatabaseContext.create_geographic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (parts : (Gen.iso19111.factory.GeodeticComponents α)) (coordinate_system : (Gen.iso19111.model.EllipsoidalCS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let (name, deprecated) := (Gen.iso19111.factory.object_name (α := α)) parts.crs_name
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  identified := ({ identified with deprecated := deprecated } : (Gen.iso19111.model.Identified α))
  return ({ identified := identified, datum := some (Gen.iso19111.factory.DatabaseContext.geodetic_reference_frame (α := α) self parts), ensemble := none, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))

end ProjModel
