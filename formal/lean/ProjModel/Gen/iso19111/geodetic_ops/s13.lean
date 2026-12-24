-- Written by formal/extract from src/iso19111/geodetic_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.compound.s12
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.geodetic_ops.s00
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.geodetic_ops.s03
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.geodetic_ops.geographic_to_geographic {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let some offset := (Gen.iso19111.geodetic_ops.prime_meridian_offset (α := α)) source target
    | return #[]
  let name := (Gen.iso19111.geodetic_ops.transformation_name (α := α)) (Gen.iso19111.model.Crs.name (α := α) source) (Gen.iso19111.model.Crs.name (α := α) target)
  let same_datum := Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule
  let (source_height, target_height) := ((Gen.iso19111.geodetic_ops.vertical_unit (α := α)) left, (Gen.iso19111.geodetic_ops.vertical_unit (α := α)) right)
  let axis_reversal := (Gen.iso19111.geodetic_ops.axis_reversal_between (α := α)) left right
  if ((Num.abs (source_height - target_height)) > (Num.epsilon : α)) ∧ (((Gen.iso19111.geodetic_ops.same_ellipsoid (α := α)) source target) = true) then
    if (Num.eq (Gen.iso19111.model.Measure.value' (α := α) offset) (0.0 : α)) ∧ (¬ (axis_reversal = true)) then
      if Num.eq target_height (0.0 : α) then
        throw (Gen.iso19111.model.FactoryError.Invalid "Conversion factor of target unit is 0")
      let t'1 ← (Gen.iso19111.model.Conversion.create_change_vertical_unit (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) (source_height / target_height)
      let conversion := Gen.iso19111.model.Conversion.with_endpoints (α := α) t'1 source target
      return #[Gen.iso19111.model.CoordinateOperation.Conversion conversion]
    let t'2 ← (Gen.iso19111.geodetic_ops.geodetic_proj_based (α := α)) source target
    return #[Gen.iso19111.model.CoordinateOperation.Transformation t'2]
  if (same_datum = true) ∧ (axis_reversal = true) then
    let t'3 ← (Gen.iso19111.geodetic_ops.axis_order_change (α := α)) source target left right
    return #[t'3]
  let (source_pm, target_pm) := ((Gen.iso19111.geodetic_ops.prime_meridian_si (α := α)) source, (Gen.iso19111.geodetic_ops.prime_meridian_si (α := α)) target)
  let mut t'4 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
  if (((Gen.iso19111.geodetic_ops.same_ellipsoid (α := α)) source target) = true) ∧ (¬ Num.eq source_pm target_pm) then
    let t'5 ← (Gen.iso19111.geodetic_ops.longitude_rotation (α := α)) name source target offset
    t'4 := #[Gen.iso19111.model.CoordinateOperation.Transformation t'5]
  else
    if (Num.eq source_pm (0.0 : α)) ∧ (¬ Num.eq target_pm (0.0 : α)) then
      let t'6 ← (Gen.iso19111.geodetic_ops.altered_prime_meridian (α := α)) target source right
      let mut altered := t'6
      altered := ({ altered with identified := ({ altered.identified with domains := #[Gen.iso19111.factory.world_extent (α := α)] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
      let intermediate := Gen.iso19111.model.Crs.Geographic altered
      let intermediate_name := Gen.iso19111.model.Crs.name (α := α) intermediate
      let t'7 ← (Gen.iso19111.geodetic_ops.geographic_offset (α := α)) source intermediate rule
      let t'8 ← (Gen.iso19111.geodetic_ops.longitude_rotation (α := α)) ((Gen.iso19111.geodetic_ops.transformation_name (α := α)) (Gen.iso19111.model.Crs.name (α := α) source) intermediate_name) intermediate target offset
      t'4 := #[Gen.iso19111.model.CoordinateOperation.Transformation t'7, Gen.iso19111.model.CoordinateOperation.Transformation t'8]
    else
      if ¬ Num.eq source_pm target_pm then
        let t'9 ← (Gen.iso19111.geodetic_ops.altered_prime_meridian (α := α)) source target left
        let intermediate := Gen.iso19111.model.Crs.Geographic t'9
        let intermediate_name := Gen.iso19111.model.Crs.name (α := α) intermediate
        let t'10 ← (Gen.iso19111.geodetic_ops.longitude_rotation (α := α)) ((Gen.iso19111.geodetic_ops.transformation_name (α := α)) (Gen.iso19111.model.Crs.name (α := α) source) intermediate_name) source intermediate offset
        let t'11 ← (Gen.iso19111.geodetic_ops.geographic_offset (α := α)) intermediate target rule
        t'4 := #[Gen.iso19111.model.CoordinateOperation.Transformation t'10, Gen.iso19111.model.CoordinateOperation.Transformation t'11]
      else
        let t'12 ← (Gen.iso19111.geodetic_ops.geographic_offset (α := α)) source target rule
        t'4 := #[Gen.iso19111.model.CoordinateOperation.Transformation t'12]
  let steps := t'4
  if (Int.ofNat steps.size) = (1 : Int) then
    return steps
  return #[(Gen.iso19111.compound.compute_metadata_unchecked (α := α)) steps]

mutual

partial def Gen.iso19111.geodetic_ops.geodetic_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let source_geographic := (Gen.iso19111.factory.geographic_of (α := α)) source
  let target_geographic := (Gen.iso19111.factory.geographic_of (α := α)) target
  match (source_geographic, target_geographic) with
  | (some left, some right) =>
    return (← (Gen.iso19111.geodetic_ops.geographic_to_geographic (α := α)) source target left right rule)
  | _ =>
    pure ()
  let same_datum := Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule
  match ((Gen.iso19111.geodetic_ops.is_geocentric (α := α)) source, (Gen.iso19111.geodetic_ops.is_geocentric (α := α)) target, source_geographic.isSome, target_geographic.isSome) with
  | (true, false, _, true) | (false, true, true, _) =>
    if (same_datum = true) ∨ ((rule = Gen.iso19111.geodetic_ops.BallparkRule.Forced) ∧ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true)) then
      let t'1 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source target
      let operation := t'1
      return #[Gen.iso19111.model.CoordinateOperation.Conversion operation]
    (Gen.iso19111.geodetic_ops.geographic_geocentric_different_datum (α := α)) source target rule
  | (true, true, _, _) =>
    let t'2 ← (Gen.iso19111.geodetic_ops.geocentric_translation (α := α)) source target rule
    return #[Gen.iso19111.model.CoordinateOperation.Transformation t'2]
  | _ =>
    return #[]

partial def Gen.iso19111.geodetic_ops.geographic_geocentric_different_datum {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if ¬ (((Gen.iso19111.geodetic_ops.is_geocentric (α := α)) source) = true) then
    let t'1 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_different_datum (α := α)) target source rule
    let reverse := t'1
    return reverse.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  let t'2 ← (Gen.iso19111.geodetic_ops.geocentric_intermediate (α := α)) source
  let intermediate := t'2
  let t'3 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source intermediate
  let first := Gen.iso19111.model.CoordinateOperation.Conversion t'3
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'4 ← (Gen.iso19111.geodetic_ops.geodetic_operations (α := α)) intermediate target rule
  for second in t'4 do
    found := found.push ((Gen.iso19111.compound.compute_metadata_unchecked (α := α)) #[first, second])
  return found

end

end ProjModel
