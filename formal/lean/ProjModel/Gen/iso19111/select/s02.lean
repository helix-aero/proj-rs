-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.introsort
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.select.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.select.collect_file_parameters.once {α : Type} [Num α] (rec' : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (names : (Array String)), (Array String)) (operation : (Gen.iso19111.model.CoordinateOperation α)) (names : (Array String)) : (Array String) := Id.run do
  let mut names := names
  let mut t'1 : (Array (Gen.iso19111.model.ParameterValue α)) := default
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    match Gen.iso19111.model.OperationMethod.proj_based_text (α := α) transformation.method with
    | some text =>
      names := names ++ ((Gen.iso19111.pipeline.used_grid_names (α := α)) text)
    | _ =>
      pure ()
    t'1 := (Gen.iso19111.model.Transformation.parameters' (α := α) transformation).map (Gen.iso19111.model.Parameter.value' (α := α))
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    match Gen.iso19111.model.OperationMethod.proj_based_text (α := α) conversion.method with
    | some text =>
      names := names ++ ((Gen.iso19111.select.proj_based_grid_names (α := α)) text)
      return names
    | _ =>
      pure ()
    t'1 := conversion.parameters.map (Gen.iso19111.model.Parameter.value' (α := α))
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    for step in Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated do
      let t'10 := rec' step.operation names
      names := t'10
    return names
  let values := t'1
  for value in values do
    match value with
    | Gen.iso19111.model.ParameterValue.Filename text =>
      names := names ++ (((Rs.split text (Rs.pChar ',')).filter (fun (name : String) => !name.isEmpty)).map (fun (x__ : String) => x__))
    | _ =>
      pure ()
  return names

@[nospecialize] def Gen.iso19111.select.collect_file_parameters.deep {α : Type} [Num α] (n : Nat) : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (names : (Array String)), (Array String) :=
  match n with
  | 0 => fun operation names => default
  | n + 1 => fun operation names => Gen.iso19111.select.collect_file_parameters.once (α := α) (Gen.iso19111.select.collect_file_parameters.deep (α := α) n) operation names

@[nospecialize] def Gen.iso19111.select.collect_file_parameters {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (names : (Array String)) : (Array String) :=
  Gen.iso19111.select.collect_file_parameters.once (α := α) (Gen.iso19111.select.collect_file_parameters.deep (α := α) Rs.loopFuel) operation names

@[nospecialize] def Gen.iso19111.select.step_count {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Int :=
  (let t'1 := operation; match t'1 with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (if (concatenated.proj_based.isNone = true) then (Int.ofNat (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated).size) else (match t'1 with | _ => (1 : Int))) | _ => (match t'1 with | _ => (1 : Int)))

@[nospecialize] def Gen.iso19111.select.collect_grids.once {α : Type} [Num α] (rec' : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (names : (Array String)), (Array String)) (operation : (Gen.iso19111.model.CoordinateOperation α)) (names : (Array String)) : (Array String) := Id.run do
  let mut names := names
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    match Gen.iso19111.model.OperationMethod.proj_based_text (α := α) transformation.method with
    | some text =>
      names := names ++ ((Gen.iso19111.pipeline.used_grid_names (α := α)) text)
    | _ =>
      pure ()
    for parameter in Gen.iso19111.model.Transformation.parameters' (α := α) transformation do
      if (Gen.iso19111.model.Parameter.code' (α := α) parameter) = (Gen.iso19111.select.NADCON_LONGITUDE_FILE_PARAMETER (α := α) : String) then
        continue
      match Gen.iso19111.model.Parameter.value' (α := α) parameter with
      | Gen.iso19111.model.ParameterValue.Filename text =>
        names := names ++ (((Rs.split text (Rs.pChar ',')).filter (fun (name : String) => (!name.isEmpty) && (decide (name ≠ "null")))).map (fun (x__ : String) => x__))
      | _ =>
        pure ()
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    for step in Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated do
      let t'8 := rec' step.operation names
      names := t'8
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    pure ()
  return names

@[nospecialize] def Gen.iso19111.select.collect_grids.deep {α : Type} [Num α] (n : Nat) : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (names : (Array String)), (Array String) :=
  match n with
  | 0 => fun operation names => default
  | n + 1 => fun operation names => Gen.iso19111.select.collect_grids.once (α := α) (Gen.iso19111.select.collect_grids.deep (α := α) n) operation names

@[nospecialize] def Gen.iso19111.select.collect_grids {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (names : (Array String)) : (Array String) :=
  Gen.iso19111.select.collect_grids.once (α := α) (Gen.iso19111.select.collect_grids.deep (α := α) Rs.loopFuel) operation names

@[nospecialize] def Gen.iso19111.select.grid_names {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Array String) := Id.run do
  let mut names : (Array String) := #[]
  let t'2 := Gen.iso19111.select.collect_grids (α := α) operation names
  names := t'2
  return names

@[nospecialize] def Gen.iso19111.select.pseudo_area_of {α : Type} [Num α] (operation : (Option (Gen.iso19111.model.BoundingBox α))) (extents : (Gen.iso19111.factory.SortExtents α)) : α := Id.run do
  let some operation'1 := operation
    | return (0.0 : α)
  let area_of := fun (bbox : (Option (Gen.iso19111.model.BoundingBox α))) => (Option.map (fun (bbox'3 : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.pseudo_area (α := α) bbox'3) bbox).getD (0.0 : α)
  let meet := (fun (domain : (Option (Gen.iso19111.model.ObjectDomain α))) => (do
          let t'4 ← domain
          let domain'5 := t'4
          let bbox := Gen.iso19111.model.ObjectDomain.bounding_box (α := α) domain'5
          if (bbox.isSome || (Gen.iso19111.model.ObjectDomain.area' (α := α) domain'5).isSome) then some (bbox.bind (fun (bbox'6 : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.extent_intersection (α := α) operation'1 bbox'6)) else none))
  match meet extents.area with
  | some met =>
    return area_of met
  | _ =>
    pure ()
  match (meet extents.source, meet extents.target) with
  | (some x, some y) =>
    let both := (x.bind fun x => y.map fun y => (x, y)).bind (fun ((x'7, y'8) : ((Gen.iso19111.model.BoundingBox α) × (Gen.iso19111.model.BoundingBox α))) => Gen.iso19111.model.BoundingBox.extent_intersection (α := α) x'7 y'8)
    return ((area_of x) + (area_of y)) - (area_of both)
  | (some met, none) | (none, some met) =>
    return area_of met
  | (none, none) =>
    return Gen.iso19111.model.BoundingBox.pseudo_area (α := α) operation'1

@[nospecialize] def Gen.iso19111.select.sort {α : Type} [Num α] (candidates : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α)))) : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) := Id.run do
  let order := (Gen.iso19111.introsort.sorted_indices (α := α)) (Int.ofNat candidates.size) (fun (left : Int) (right : Int) => (Gen.iso19111.select.precedes (α := α)) (Rs.idx candidates left).2 (Rs.idx candidates right).2)
  let mut out : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) := #[]
  for index in order do
    out := out.push (Rs.idx candidates index)
  return out

@[nospecialize] def Gen.iso19111.select.discard_missing {α : Type} [Num α] (ranked : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α)))) : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) :=
  ranked.filter (fun ((_, characteristics) : ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) => characteristics.grids_available)

@[nospecialize] def Gen.iso19111.select.lat_or_northing_first {α : Type} [Num α] (target : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let mut t'1 : (Array (Gen.iso19111.model.Axis α)) := default
  match target with
  | Gen.iso19111.model.Crs.Geographic crs =>
    t'1 := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)
  | Gen.iso19111.model.Crs.Projected crs =>
    t'1 := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs)
  | _ =>
    return false
  let axes := t'1
  return (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => match axis.direction with | "north" | "south" => true | _ => false) (Rs.getO axes 0)).getD false

@[nospecialize] def Gen.iso19111.select.horizontal_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.Crs.Compound compound => (let t'1 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound; (let part__2 := t'1; if ((part__2.size = 2)) then (let horizontal := Rs.idx part__2 0; let u_vertical := Rs.idx part__2 1; horizontal) else (match t'1 with | _ => crs))) | other => other

structure Gen.iso19111.select.ExactChoice (α : Type) where
  definition : String
  operation : (Gen.iso19111.model.CoordinateOperation α)
  source : (Gen.iso19111.model.Crs α)
  target : (Gen.iso19111.model.Crs α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.select.sort_written {α : Type} [Num α] (candidates : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α)))) : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) := Id.run do
  let order := (Gen.iso19111.introsort.sorted_indices (α := α)) (Int.ofNat candidates.size) (fun (left : Int) (right : Int) => (Gen.iso19111.select.precedes (α := α)) (Rs.idx candidates left).2 (Rs.idx candidates right).2)
  let mut taken := Array.replicate (Int.toNat (Int.ofNat candidates.size)) false
  let mut out : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) := #[]
  for index in order do
    if ¬ ((Rs.idx taken index) = true) then
      taken := Rs.setIdx taken index true
      out := out.push (Rs.idx candidates index)
  return out

end ProjModel
