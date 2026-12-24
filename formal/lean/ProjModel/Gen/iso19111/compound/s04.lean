-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_ops.s02
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.compound.s01
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.compound.s03
import ProjModel.Gen.iso19111.derived.s03
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.is_etrs89_ensemble_pair {α : Type} [Num α] (first : (Gen.iso19111.model.CoordinateOperation α)) (second : (Gen.iso19111.model.CoordinateOperation α)) (largest : α) : Bool := Id.run do
  let ACCURACY_ENSEMBLE_ETRS89 : α := (0.1 : α)
  let (some crs1, some middle, some crs2) := ((Gen.iso19111.bound_ops.operation_source (α := α)) first, (Gen.iso19111.bound_ops.operation_target (α := α)) first, (Gen.iso19111.bound_ops.operation_target (α := α)) second)
    | return false
  return (((decide (largest ≤ ACCURACY_ENSEMBLE_ETRS89)) && ((decide ((Gen.iso19111.model.Crs.name (α := α) middle) = "ETRS89")) || (Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) middle) (Rs.pStr "ETRF")))) && (Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) crs1) (Rs.pStr "ETRS89-"))) && (Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) crs2) (Rs.pStr "ETRS89-"))

opaque Gen.iso19111.compound.compound_point_motion {α : Type} [Num α] (a0 : Gen.iso19111.factory.CoordinateOperationFactory) (a1 : (Gen.iso19111.model.Crs α)) (a2 : (Gen.iso19111.model.Crs α)) (a3 : (Gen.iso19111.factory.Epochs α)) (a4 : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))

opaque Gen.iso19111.compound.compound_to_compound {α : Type} [Num α] (a0 : Gen.iso19111.factory.CoordinateOperationFactory) (a1 : (Gen.iso19111.model.Crs α)) (a2 : (Gen.iso19111.model.Crs α)) (a3 : (Gen.iso19111.factory.Epochs α)) (a4 : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))

opaque Gen.iso19111.compound.bound_compound_to_geog3d {α : Type} [Num α] (a0 : Gen.iso19111.factory.CoordinateOperationFactory) (a1 : (Gen.iso19111.model.Crs α)) (a2 : (Gen.iso19111.model.Crs α)) (a3 : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))

def Gen.iso19111.compound.combine {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.factory.geographic_of (α := α)) target
  let geog_dst := t'1
  if ((Gen.iso19111.compound.is_null_offset (α := α)) horizontal) = true then
    let t'2 ← (Gen.iso19111.compound.proj_based_horiz_vertical (α := α)) source target horizontal vertical geog_dst
    let mut operation := t'2
    match operation with
    | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
      let mut concatenated := concatenated
      concatenated := ({ concatenated with identified := ({ concatenated.identified with domains := ((Gen.iso19111.factory.operation_extent (α := α)) vertical).toArray } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
      operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    | _ =>
      pure ()
    return (← some operation)
  let steps := #[horizontal, vertical]
  let mut t'5 : (Option (Gen.iso19111.model.ObjectDomain α)) := default
  let t'6 := (Gen.iso19111.derived.joint_extent (α := α)) steps
  match t'6 with
  | some domain =>
    t'5 := domain
  | none =>
    if ((Gen.iso19111.factory.CoordinateOperationContext.disallows_empty_intersection (α := α) context) = true) then
      return (← none)
    else
      match t'6 with
      | none =>
        t'5 := none
      | _ =>
        return default
  | _ =>
    match t'6 with
    | none =>
      t'5 := none
    | _ =>
      return default
  let domain := t'5
  let t'7 ← (Gen.iso19111.compound.proj_based_horiz_vertical (α := α)) source target horizontal vertical geog_dst
  let mut operation := t'7
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with identified := ({ concatenated.identified with domains := domain.toArray } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    pure ()
  some operation

def Gen.iso19111.compound.skip_horizontal_context {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Gen.iso19111.factory.CoordinateOperationContext α) := Id.run do
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_SKIP_HORIZONTAL (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return inner

def Gen.iso19111.compound.vertical_ballpark {α : Type} [Num α] (vertical : (Gen.iso19111.model.Crs α)) (vertical_crs : (Gen.iso19111.model.VerticalCRS α)) (horizontal_datum : (Option String)) (target_datum : (Option String)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.compound.ballpark_scale (α := α)) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical_crs)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)) (2 : Int))
  let scale := t'1
  let vertical_datum := (Gen.iso19111.compound.vertical_datum_name (α := α)) vertical_crs
  let same_datum := match (vertical_datum, target_datum) with | (some "Ellipsoid", some target'2) => decide (horizontal_datum = (some target'2)) | (some vertical'3, some target'4) => decide (vertical'3 = target'4) | _ => false
  if same_datum = true then
    return (← none)
  let name := "Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) vertical) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ " (ballpark vertical transformation, without ellipsoid height to vertical height correction)"
  let domain := (let t'5 := ((Gen.iso19111.factory.crs_extent (α := α)) vertical, (Gen.iso19111.factory.crs_extent (α := α)) target); match t'5 with | (some left, some right) => (if ((Gen.iso19111.model.ObjectDomain.is_equivalent_to (α := α) left right) = true) then left else (match t'5 with | _ => Gen.iso19111.factory.world_extent (α := α))) | _ => (match t'5 with | _ => Gen.iso19111.factory.world_extent (α := α)))
  Option.map Gen.iso19111.model.CoordinateOperation.Transformation ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) vertical target (1069 : Int) #[(Gen.iso19111.model.ParameterValue.scale (α := α)) scale] domain).toOption

def Gen.iso19111.compound.op_name {α : Type} [Num α] (prefix' : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : String := Id.run do
  let (source_name, target_name) := (Gen.iso19111.model.Crs.name (α := α) source, Gen.iso19111.model.Crs.name (α := α) target)
  let (source_qualifier, target_qualifier) := ("", "")
  let mut source_qualifier := source_qualifier
  let mut target_qualifier := target_qualifier
  if source_name = target_name then
    source_qualifier := (Gen.iso19111.compound.qualifier (α := α)) source
    target_qualifier := (Gen.iso19111.compound.qualifier (α := α)) target
    if source_qualifier = target_qualifier then
      source_qualifier := ""
      target_qualifier := ""
  return prefix' ++ " from " ++ source_name ++ source_qualifier ++ " to " ++ target_name ++ target_qualifier

def Gen.iso19111.compound.null_offset {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.factory.geographic_of (α := α)) source
  let t'2 ← (Gen.iso19111.factory.geographic_of (α := α)) target
  let (src, dst) := (t'1, t'2)
  if ¬ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true) then
    return (← none)
  let meridian := fun (crs : (Gen.iso19111.model.Crs α)) => Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame))) ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs)
  if (match (meridian source), (meridian target) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = false then
    return (← none)
  let vertical_factor := fun (geog : (Gen.iso19111.model.GeographicCRS α)) => (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog)) (2 : Int))).getD (1.0 : α)
  if ¬ Num.eq (vertical_factor src) (vertical_factor dst) then
    return (← none)
  let three_d := (decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) src)).size) = (3 : Int))) || (decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) dst)).size) = (3 : Int)))
  let (code, values) := if three_d = true then ((9660 : Int), #[(Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.length (α := α)) (0.0 : α)]) else ((9619 : Int), #[(Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α)])
  let domain := (let t'3 := ((Gen.iso19111.factory.crs_extent (α := α)) source, (Gen.iso19111.factory.crs_extent (α := α)) target); match t'3 with | (some left, some right) => (if ((Gen.iso19111.model.ObjectDomain.is_equivalent_to (α := α) left right) = true) then left else (match t'3 with | _ => Gen.iso19111.factory.world_extent (α := α))) | _ => (match t'3 with | _ => Gen.iso19111.factory.world_extent (α := α)))
  let name := (Gen.iso19111.compound.op_name (α := α)) (Gen.iso19111.compound.NULL_GEOGRAPHIC_OFFSET (α := α) : String) source target
  let t'4 ← ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target code values domain).toOption
  let mut operation := t'4
  operation := ({ operation with accuracy := some (0.0 : α) } : (Gen.iso19111.model.Transformation α))
  some (Gen.iso19111.model.CoordinateOperation.Transformation operation)

def Gen.iso19111.compound.geographic_height_change {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.factory.geographic_of (α := α)) source
  let t'2 ← (Gen.iso19111.factory.geographic_of (α := α)) target
  let (src, dst) := (t'1, t'2)
  if (¬ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true)) ∨ (((Gen.iso19111.compound.horizontal_axes_reversed (α := α)) src dst) = true) then
    return (← none)
  let src_factor := (Gen.iso19111.compound.vertical_si (α := α)) src
  let dst_factor := (Gen.iso19111.compound.vertical_si (α := α)) dst
  if (Num.eq src_factor dst_factor) ∨ (Num.eq dst_factor (0.0 : α)) then
    return (← none)
  let name := "Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target)
  Option.map Gen.iso19111.model.CoordinateOperation.Transformation ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target (1069 : Int) #[(Gen.iso19111.model.ParameterValue.scale (α := α)) (src_factor / dst_factor)] (Gen.iso19111.factory.world_extent (α := α))).toOption

def Gen.iso19111.compound.vertical_to_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let (Gen.iso19111.model.Crs.Vertical src, Gen.iso19111.model.Crs.Vertical dst) := (source, target)
    | return (← none)
  let t'1 ← (Gen.iso19111.compound.ballpark_scale (α := α)) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) src)) (some (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) dst)))
  let scale := t'1
  let domain := (let t'2 := ((Gen.iso19111.factory.crs_extent (α := α)) source, (Gen.iso19111.factory.crs_extent (α := α)) target); match t'2 with | (some left, some right) => (if ((Gen.iso19111.model.ObjectDomain.is_equivalent_to (α := α) left right) = true) then left else (match t'2 with | _ => Gen.iso19111.factory.world_extent (α := α))) | _ => (match t'2 with | _ => Gen.iso19111.factory.world_extent (α := α)))
  if ((Gen.iso19111.compound.vertical_datum_name (α := α)) src) ≠ ((Gen.iso19111.compound.vertical_datum_name (α := α)) dst) then
    return (← Option.map Gen.iso19111.model.CoordinateOperation.Transformation ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ " (ballpark vertical transformation)")) source target (1069 : Int) #[(Gen.iso19111.model.ParameterValue.scale (α := α)) scale] domain).toOption)
  let (src_axis, dst_axis) := (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) src), Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) dst))
  let reversal := ((decide ((Gen.iso19111.model.Axis.direction' (α := α) src_axis) = "up")) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) dst_axis) = "down"))) || ((decide ((Gen.iso19111.model.Axis.direction' (α := α) src_axis) = "down")) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) dst_axis) = "up")))
  let unit_changes := decide (¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src_axis)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) dst_axis)))
  let props := Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Conversion from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target))
  let conversion := if (unit_changes = true) ∨ (¬ (reversal = true)) then ((Gen.iso19111.model.Conversion.create_change_vertical_unit (α := α)) props scale) else ((Gen.iso19111.model.Conversion.create_height_depth_reversal (α := α)) props)
  let t'3 ← conversion.toOption
  let mut conversion'4 := Gen.iso19111.model.Conversion.with_endpoints (α := α) t'3 source target
  conversion'4 := ({ conversion'4 with identified := ({ conversion'4.identified with domains := #[domain] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  some (Gen.iso19111.model.CoordinateOperation.Conversion conversion'4)

opaque Gen.iso19111.compound.vertical_pivot {α : Type} [Num α] (a0 : Gen.iso19111.factory.CoordinateOperationFactory) (a1 : (Gen.iso19111.model.Crs α)) (a2 : (Gen.iso19111.model.Crs α)) (a3 : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))

opaque Gen.iso19111.compound.bound_horizontal_and_vertical_to_other_datum {α : Type} [Num α] (a0 : Gen.iso19111.factory.CoordinateOperationFactory) (a1 : (Gen.iso19111.model.Crs α)) (a2 : (Gen.iso19111.model.Crs α)) (a3 : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α))))

def Gen.iso19111.compound.horizontal_null_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let steps := #[horizontal, vertical]
  let t'1 ← (Gen.iso19111.compound.proj_based_operation (α := α)) ((Gen.iso19111.model.CoordinateOperation.name (α := α) horizontal) ++ " + " ++ (Gen.iso19111.model.CoordinateOperation.name (α := α) vertical)) source target steps none ({ kind := Gen.iso19111.model.ProjBasedKind.HorizNullVertical, horizontal := horizontal, vertical := vertical, last := none, interpolation := interpolation, inverted := false } : (Gen.iso19111.model.ProjBased α))
  let mut operation := t'1
  match (Gen.iso19111.derived.joint_extent (α := α)) steps with
  | some (some domain) =>
    match operation with
    | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
      let mut concatenated := concatenated
      concatenated := ({ concatenated with identified := ({ concatenated.identified with domains := #[domain] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
      operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    | _ =>
      pure ()
  | _ =>
    pure ()
  some ((Gen.iso19111.compound.with_remarks (α := α)) operation #[horizontal, vertical])

end ProjModel
