-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.geodetic_ops.s00
import ProjModel.Gen.iso19111.geodetic_ops.s13
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.factory.forced_ballpark_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  match ((Gen.iso19111.factory.geographic_of (α := α)) source, (Gen.iso19111.factory.geographic_of (α := α)) target) with
  | (some left, some right) =>
    return ((Gen.iso19111.geodetic_ops.geographic_to_geographic (α := α)) source target left right Gen.iso19111.geodetic_ops.BallparkRule.Forced).toOption.getD default
  | _ =>
    pure ()
  let mut t'1 : (String × Int × (Array (Gen.iso19111.model.ParameterValue α)) × (Gen.iso19111.model.ObjectDomain α)) := default
  match (source, target) with
  | (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _), Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _)) =>
    t'1 := ("Ballpark geocentric translation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target), (1031 : Int), Array.replicate (Int.toNat (3 : Int)) ((Gen.iso19111.model.ParameterValue.length (α := α)) (0.0 : α)), Gen.iso19111.factory.world_extent (α := α))
  | _ =>
    return #[]
  let (name, code, values, domain) := t'1
  return (Except.map (fun (operation : (Gen.iso19111.model.Transformation α)) => #[Gen.iso19111.model.CoordinateOperation.Transformation operation]) ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target code values domain)).toOption.getD default

def Gen.iso19111.factory.ballpark_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  if (Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule) = true then
    return #[]
  return (Gen.iso19111.factory.forced_ballpark_operations (α := α)) source target

end ProjModel
