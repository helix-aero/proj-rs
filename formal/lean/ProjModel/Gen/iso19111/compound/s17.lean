-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.compound.s12
import ProjModel.Gen.iso19111.compound.s16
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.proj_geoid_operation {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) (grid : String) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← (Gen.iso19111.factory.grid_name_operations (α := α)) context grid
  let on_grid := t'1
  let vertical_datum := (Gen.iso19111.compound.vertical_datum_name (α := α)) vertical
  let same_datum := on_grid.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => match Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation with | some (Gen.iso19111.model.Crs.Vertical target) => vertical_datum.isSome && (decide (((Gen.iso19111.compound.vertical_datum_name (α := α)) target) = vertical_datum)) | _ => false)
  let candidates := if same_datum.isEmpty = true then on_grid else same_datum
  let mut best : (Option Int) := none
  let mut accuracy := (-1.0 : α)
  if model.accuracy.isNone = true then
    for (index, operation) in candidates.mapIdx fun k x => ((k : Int), x) do
      let candidate := (Gen.iso19111.model.CoordinateOperation.accuracy (α := α) operation).getD (-1.0 : α)
      if (candidate - accuracy) > (1.0e-10 : α) then
        accuracy := candidate
        best := some index
  let domain := ((best.bind (fun (index : Int) => Rs.getO candidates index)).or (Rs.getO candidates 0)).bind (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Rs.getO (Gen.iso19111.model.CoordinateOperation.domains (α := α) operation) 0)
  let interpolation := match model.interpolation_crs with | some (Gen.iso19111.model.Crs.Geographic interpolation) => interpolation | _ => geog
  let accuracy'2 := model.accuracy.or (if (decide (accuracy ≥ (0.0 : α))) then some accuracy else none)
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.compound.op_name (α := α)) "Transformation" (Gen.iso19111.model.Crs.Vertical vertical) (Gen.iso19111.model.Crs.Geographic interpolation))
  identified := ({ identified with domains := domain.toArray } : (Gen.iso19111.model.Identified α))
  let transformation := ({ identified := identified, method := (Gen.iso19111.model.OperationMethod.create (α := α)) "GravityRelatedHeight to Geographic3D" #[], parameters := #[({ name := "Geoid (height correction) model file", code_space := "EPSG", code := "8666", value := (Gen.iso19111.model.ParameterValue.filename (α := α)) grid } : (Gen.iso19111.model.Parameter α))], source := some (Gen.iso19111.model.Crs.Vertical vertical), target := some (Gen.iso19111.model.Crs.Geographic interpolation), interpolation := none, accuracy := accuracy'2, accuracy_text := Option.map (fun (value : α) => Num.disp value) accuracy'2, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))
  return some (Gen.iso19111.model.CoordinateOperation.Transformation transformation)

def Gen.iso19111.compound.model_operations {α : Type} [Num α] (vertical_metre : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut t'1 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
  match Rs.getO model.identifiers 0 with
  | some id' =>
    let t'3 ← (Gen.iso19111.factory.registered_operation (α := α)) context (Gen.iso19111.model.Identifier.code_space' (α := α) id') (Gen.iso19111.model.Identifier.code' (α := α) id')
    t'1 := #[t'3]
  | none =>
    match Rs.stripPrefix (Gen.iso19111.model.GeoidModel.name' (α := α) model) (Rs.pStr "PROJ ") with
    | some grid =>
      let t'5 ← (Gen.iso19111.compound.proj_geoid_operation (α := α)) vertical_metre geog model grid context
      t'1 := t'5.toArray
    | none =>
      let t'6 ← (Gen.iso19111.factory.geoid_model_operations (α := α)) context (Gen.iso19111.model.GeoidModel.name' (α := α) model)
      t'1 := t'6
  return t'1

def Gen.iso19111.compound.geoid_vertical_non_metre {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let vertical_crs := Gen.iso19111.model.Crs.Vertical vertical
  let vertical_metre := (Gen.iso19111.compound.vertical_metre_crs (α := α)) vertical
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for model in Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vertical do
    let t'1 ← (Gen.iso19111.compound.model_operations (α := α)) vertical_metre geog model context
    for operation in t'1 do
      let to_vertical := match (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation) with | (some (Gen.iso19111.model.Crs.Vertical _), some (Gen.iso19111.model.Crs.Geographic _)) => some operation | (some (Gen.iso19111.model.Crs.Geographic _), some (Gen.iso19111.model.Crs.Vertical _)) => some (Gen.iso19111.model.CoordinateOperation.inverse (α := α) operation) | _ => none
      let some operation'2 := to_vertical
        | continue
      let some (Gen.iso19111.model.Crs.Vertical operation_vertical) := Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation'2
        | continue
      if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) (Gen.iso19111.model.Crs.Vertical operation_vertical) vertical_crs) = true then
        operations := operations.push operation'2
        continue
      let some conversion := (Gen.iso19111.compound.vertical_to_vertical (α := α)) vertical_crs (Gen.iso19111.model.Crs.Vertical operation_vertical)
        | continue
      let steps := #[conversion, operation'2]
      operations := operations.push ((Gen.iso19111.compound.concatenate_vertical_steps (α := α)) steps vertical_crs geog)
  return operations

mutual

partial def Gen.iso19111.compound.geoid_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut t'1 : ((Gen.iso19111.model.VerticalCRS α) × (Gen.iso19111.model.Crs α) × Bool) := default
  match (source, target) with
  | (Gen.iso19111.model.Crs.Vertical vertical, geog) =>
    t'1 := (vertical, geog, true)
  | (geog, Gen.iso19111.model.Crs.Vertical vertical) =>
    t'1 := (vertical, geog, false)
  | _ =>
    return #[]
  let (vertical, geog, from_vertical) := t'1
  let some geog'2 := (Gen.iso19111.factory.geographic_of (α := α)) geog
    | return #[]
  let geog_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog'2)
  let vertical_axis := Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical)
  if ((Int.ofNat geog_axes.size) ≠ (3 : Int)) ∨ ((Gen.iso19111.model.Axis.direction' (α := α) vertical_axis) ≠ "up") then
    return #[]
  if ¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx geog_axes (2 : Int)))) (1.0 : α) then
    let t'3 ← (Gen.iso19111.compound.geoid_vertical_non_metre_geographic (α := α)) vertical geog'2 context
    let operations := t'3
    if from_vertical = true then
      return operations
    return operations.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  if ¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) vertical_axis)) (1.0 : α) then
    let t'4 ← (Gen.iso19111.compound.geoid_vertical_non_metre (α := α)) vertical geog'2 context
    let operations := t'4
    if from_vertical = true then
      return operations
    return operations.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for model in Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vertical do
    let t'5 ← (Gen.iso19111.compound.model_operations (α := α)) vertical geog'2 model context
    for operation in t'5 do
      let to_vertical := match (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation) with | (some (Gen.iso19111.model.Crs.Vertical _), some (Gen.iso19111.model.Crs.Geographic _)) => some operation | (some (Gen.iso19111.model.Crs.Geographic _), some (Gen.iso19111.model.Crs.Vertical _)) => some (Gen.iso19111.model.CoordinateOperation.inverse (α := α) operation) | _ => none
      let some operation'6 := to_vertical
        | continue
      let kept := ((Option.map (fun (target'7 : (Gen.iso19111.model.Crs α)) => decide ((Gen.iso19111.model.Crs.name (α := α) target'7) = (Gen.iso19111.model.VerticalCRS.name (α := α) vertical))) (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation'6)).getD false) || ((Option.map (fun (source'8 : (Gen.iso19111.model.Crs α)) => decide ((Gen.iso19111.model.Crs.name (α := α) source'8) = (Gen.iso19111.model.VerticalCRS.name (α := α) vertical))) (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation'6)).getD false)
      if kept = true then
        operations := operations.push operation'6
  if from_vertical = true then
    return operations
  return operations.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))

partial def Gen.iso19111.compound.geoid_vertical_non_metre_geographic {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let height_axis := Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog)) (2 : Int)
  let geog_metre := Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.compound.promote_with_axis (α := α)) geog none)
  let vertical_crs := Gen.iso19111.model.Crs.Vertical vertical
  let t'1 ← (Gen.iso19111.compound.geoid_vertical (α := α)) vertical_crs geog_metre context
  let metre_operations := t'1
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for operation in metre_operations do
    let some (Gen.iso19111.model.Crs.Geographic operation_geog) := Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation
      | continue
    let with_request_height := Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.compound.promote_with_axis (α := α)) operation_geog height_axis)
    let some unit_change := (Gen.iso19111.compound.geographic_height_change (α := α)) (Gen.iso19111.model.Crs.Geographic operation_geog) with_request_height
      | continue
    match (Gen.iso19111.compound.compute_metadata (α := α)) #[operation, unit_change] context with
    | some joined =>
      operations := operations.push joined
    | _ =>
      pure ()
  return operations

end

end ProjModel
