-- Written by formal/extract from src/iso19111/geodetic_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.geodetic_ops.s00
import ProjModel.Gen.iso19111.geodetic_ops.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.transform_export.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.geodetic_ops.build_op_name {α : Type} [Num α] (op_type : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : String := Id.run do
  let (source_qualifier, target_qualifier) := ("", "")
  let mut source_qualifier := source_qualifier
  let mut target_qualifier := target_qualifier
  if (Gen.iso19111.model.Crs.name (α := α) source) = (Gen.iso19111.model.Crs.name (α := α) target) then
    source_qualifier := (Gen.iso19111.geodetic_ops.qualifier (α := α)) source
    target_qualifier := (Gen.iso19111.geodetic_ops.qualifier (α := α)) target
    if source_qualifier = target_qualifier then
      source_qualifier := ""
      target_qualifier := ""
  return op_type ++ " from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ source_qualifier ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ target_qualifier

@[nospecialize] def Gen.iso19111.geodetic_ops.inverse_operation_name {α : Type} [Num α] (name : String) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (kind : Gen.iso19111.geodetic_ops.NamedOperationKind) : String := Id.run do
  let INVERSE_OF : String := "Inverse of "
  let op_type := if (Rs.startsWith name (Rs.pStr (Gen.iso19111.geodetic_ops.BALLPARK_GEOCENTRIC_TRANSLATION (α := α) : String))) = true then (Gen.iso19111.geodetic_ops.BALLPARK_GEOCENTRIC_TRANSLATION (α := α) : String) else (if (Rs.startsWith name (Rs.pStr (Gen.iso19111.geodetic_ops.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String))) = true then (Gen.iso19111.geodetic_ops.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String) else (if (Rs.startsWith name (Rs.pStr (Gen.iso19111.geodetic_ops.NULL_GEOGRAPHIC_OFFSET (α := α) : String))) = true then (Gen.iso19111.geodetic_ops.NULL_GEOGRAPHIC_OFFSET (α := α) : String) else (if (Rs.startsWith name (Rs.pStr (Gen.iso19111.geodetic_ops.NULL_GEOCENTRIC_TRANSLATION (α := α) : String))) = true then (Gen.iso19111.geodetic_ops.NULL_GEOCENTRIC_TRANSLATION (α := α) : String) else (if ((Rs.startsWith name (Rs.pStr "Conversion from ")) = true) ∨ (kind = Gen.iso19111.geodetic_ops.NamedOperationKind.Conversion) then "Conversion" else (if (kind = Gen.iso19111.geodetic_ops.NamedOperationKind.Transformation) ∨ ((Rs.startsWith name (Rs.pStr "Transformation from ")) = true) then "Transformation" else "Operation")))))
  let mut result : String := ""
  if ¬ (name.isEmpty = true) then
    let split := ((decide (kind ≠ Gen.iso19111.geodetic_ops.NamedOperationKind.Transformation)) && (decide (kind ≠ Gen.iso19111.geodetic_ops.NamedOperationKind.Concatenated))) && ((Rs.startsWith name (Rs.pStr INVERSE_OF)) || (Rs.contains name (Rs.pStr " + ")))
    if split = true then
      result := (Gen.iso19111.geodetic_ops.inverse_joined_name (α := α)) name
    else
      match (source, target) with
      | (some source'1, some target'2) =>
        if name ≠ ((Gen.iso19111.geodetic_ops.build_op_name (α := α)) op_type source'1 target'2) then
          result := (Gen.iso19111.geodetic_ops.prefixed_inverse_name (α := α)) name
      | _ =>
        result := (Gen.iso19111.geodetic_ops.prefixed_inverse_name (α := α)) name
  if result.isEmpty = true then
    match (source, target) with
    | (some source'3, some target'4) =>
      result := (Gen.iso19111.geodetic_ops.build_op_name (α := α)) op_type target'4 source'3
    | _ =>
      pure ()
  return result

@[nospecialize] def Gen.iso19111.geodetic_ops.geographic_geocentric_conversion {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← (Gen.iso19111.model.Conversion.create_geographic_geocentric (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ((Gen.iso19111.geodetic_ops.build_op_name (α := α)) "Conversion" source target))
  return Gen.iso19111.model.Conversion.with_endpoints (α := α) t'1 source target

@[nospecialize] def Gen.iso19111.geodetic_ops.axis_order_change {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let kind := if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) left)).size) = (3 : Int)) ∨ ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) right)).size) = (3 : Int)) then Gen.iso19111.buildop.AxisOrderReversal.Geographic3d else Gen.iso19111.buildop.AxisOrderReversal.TwoD
  let t'1 ← (Gen.iso19111.model.Conversion.create_axis_order_reversal (α := α)) kind
  return Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.with_endpoints (α := α) t'1 source target)

@[nospecialize] def Gen.iso19111.geodetic_ops.geocentric_translation {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let null := Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule
  let prefix' := if null = true then (Gen.iso19111.geodetic_ops.NULL_GEOCENTRIC_TRANSLATION (α := α) : String) else (Gen.iso19111.geodetic_ops.BALLPARK_GEOCENTRIC_TRANSLATION (α := α) : String)
  let t'1 ← (Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) (prefix' ++ " from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target))) source target (Gen.iso19111.geodetic_ops.METHOD_GEOCENTRIC_TRANSLATIONS (α := α) : Int) (Array.replicate (Int.toNat (3 : Int)) ((Gen.iso19111.model.ParameterValue.length (α := α)) (0.0 : α))) (Gen.iso19111.factory.world_extent (α := α))
  let mut operation := t'1
  if null = true then
    operation := ({ operation with accuracy := some (0.0 : α) } : (Gen.iso19111.model.Transformation α))
  return operation

@[nospecialize] def Gen.iso19111.geodetic_ops.geocentric_intermediate {α : Type} [Num α] (geocentric : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let Gen.iso19111.model.Crs.Geodetic geodetic := geocentric
    | throw (Gen.iso19111.model.FactoryError.Format "geocentric CRS expected for its geographic intermediate")
  let mut coordinate_system := (Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  coordinate_system := ({ coordinate_system with axes := coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" (Gen.iso19111.model.UnitOfMeasure.metre (α := α))) } : (Gen.iso19111.model.EllipsoidalCS α))
  let t'2 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) ((Gen.iso19111.model.Crs.name (α := α) geocentric) ++ " (geographic)") (Gen.iso19111.model.GeodeticCRS.datum (α := α) geodetic) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic) coordinate_system
  let mut intermediate := t'2
  intermediate := ({ intermediate with identified := ({ intermediate.identified with domains := Gen.iso19111.model.Crs.domains (α := α) geocentric } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return Gen.iso19111.model.Crs.Geographic intermediate

@[nospecialize] def Gen.iso19111.geodetic_ops.altered_prime_meridian {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (other : (Gen.iso19111.model.Crs α)) (shape : (Gen.iso19111.model.GeographicCRS α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)) := do
  let (some frame, some other_frame) := ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs, (Gen.iso19111.equiv.geodetic_frame (α := α)) other)
    | throw (Gen.iso19111.model.FactoryError.Invalid "no geodetic datum")
  (Gen.iso19111.model.GeographicCRS.create (α := α)) ((Gen.iso19111.model.Crs.name (α := α) crs) ++ " altered to use prime meridian of " ++ (Gen.iso19111.model.Crs.name (α := α) other)) (some ((Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) "" (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) other_frame))) none (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) shape)

@[nospecialize] def Gen.iso19111.geodetic_ops.geodetic_proj_based {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.model.Transformation.create_shared (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ((Gen.iso19111.geodetic_ops.transformation_name (α := α)) (Gen.iso19111.model.Crs.name (α := α) source) (Gen.iso19111.model.Crs.name (α := α) target))) (Gen.iso19111.model.Crs.share (α := α) source) (Gen.iso19111.model.Crs.share (α := α) target) none (Gen.iso19111.transform_export.PROJ_BASED_METHOD (α := α) : String) #[] #[] none
  let mut operation := t'1
  operation := ({ operation with identified := ({ operation.identified with domains := #[Gen.iso19111.factory.world_extent (α := α)] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
  return operation

@[nospecialize] def Gen.iso19111.geodetic_ops.geographic_offset {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let null := Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule
  let prefix' := if null = true then (Gen.iso19111.geodetic_ops.NULL_GEOGRAPHIC_OFFSET (α := α) : String) else (Gen.iso19111.geodetic_ops.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String)
  let domain := (let t'1 := ((Gen.iso19111.factory.crs_extent (α := α)) source, (Gen.iso19111.factory.crs_extent (α := α)) target); match t'1 with | (some left, some right) => (if ((Gen.iso19111.model.ObjectDomain.is_equivalent_to (α := α) left right) = true) then left else (match t'1 with | _ => Gen.iso19111.factory.world_extent (α := α))) | _ => (match t'1 with | _ => Gen.iso19111.factory.world_extent (α := α)))
  let three_d := (decide (((Gen.iso19111.geodetic_ops.geographic_axes (α := α)) source) = (some (3 : Int)))) || (decide (((Gen.iso19111.geodetic_ops.geographic_axes (α := α)) target) = (some (3 : Int))))
  let (code, values) := if three_d = true then ((Gen.iso19111.geodetic_ops.METHOD_GEOGRAPHIC3D_OFFSETS (α := α) : Int), #[(Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.length (α := α)) (0.0 : α)]) else ((Gen.iso19111.geodetic_ops.METHOD_GEOGRAPHIC2D_OFFSETS (α := α) : Int), #[(Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α)])
  let t'2 ← (Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ((Gen.iso19111.geodetic_ops.build_op_name (α := α)) prefix' source target)) source target code values domain
  let mut operation := t'2
  if null = true then
    operation := ({ operation with accuracy := some (0.0 : α) } : (Gen.iso19111.model.Transformation α))
  return operation

@[nospecialize] def Gen.iso19111.geodetic_ops.longitude_rotation {α : Type} [Num α] (name : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (offset : (Gen.iso19111.model.Measure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target (Gen.iso19111.geodetic_ops.METHOD_LONGITUDE_ROTATION (α := α) : Int) #[Gen.iso19111.model.ParameterValue.Measure offset] (Gen.iso19111.factory.world_extent (α := α))
  let mut rotation := t'1
  let t'3 := Gen.iso19111.model.Transformation.set_accuracy_zero (α := α) rotation
  rotation := t'3
  return rotation

@[nospecialize] def Gen.iso19111.geodetic_ops.same_ellipsoid {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let (some left, some right) := ((Gen.iso19111.equiv.geodetic_frame (α := α)) source, (Gen.iso19111.equiv.geodetic_frame (α := α)) target)
    | return false
  return Gen.iso19111.model.Ellipsoid.is_equivalent_to_with (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) right) Gen.iso19111.equiv.Equivalence.Equivalent

@[nospecialize] def Gen.iso19111.geodetic_ops.forced_geographic_geocentric {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.geodetic_ops.geodetic_proj_based (α := α)) source target
  let mut operation := t'1
  operation := ({ operation with ballpark := true } : (Gen.iso19111.model.Transformation α))
  return Gen.iso19111.model.CoordinateOperation.Transformation operation

end ProjModel
