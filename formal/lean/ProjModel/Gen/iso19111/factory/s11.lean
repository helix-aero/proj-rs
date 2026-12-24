-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s05
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s10
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.factory.registry_identity {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (String × String)) := do
  match (Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG").or (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0) with
  | some id' =>
    return (← some (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id'))
  | _ =>
    pure ()
  let name := Gen.iso19111.model.Crs.name (α := α) crs
  if (Rs.eqIgnoreCase name "unknown") = true then
    return (← none)
  let mut t'1 : Gen.iso19111.factory.ObjectType := default
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) =>
    if ((Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) = "unknown")) ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs)).getD false) = true then
      return (← none)
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int) then
      t'1 := Gen.iso19111.factory.ObjectType.Geographic2dCrs
    else
      t'1 := Gen.iso19111.factory.ObjectType.Geographic3dCrs
  | Gen.iso19111.model.Crs.Projected _ =>
    t'1 := Gen.iso19111.factory.ObjectType.ProjectedCrs
  | Gen.iso19111.model.Crs.Vertical _ =>
    t'1 := Gen.iso19111.factory.ObjectType.VerticalCrs
  | _ =>
    return (← none)
  let object_type := t'1
  let authority := if context.authority = "any" then "" else context.authority
  let t'6 ← (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db authority) name #[object_type] Gen.iso19111.factory.NameMatch.Exact (2 : Int)).toOption
  let matches' := t'6
  let t'7 := matches'
  if ¬ ((t'7.size = 1) ∧ ((match Rs.idx t'7 0 with | Gen.iso19111.factory.AuthorityObject.Crs found => true | _ => false) = true)) then
    return (← none)
  let (found) := (match Rs.idx t'7 0 with | Gen.iso19111.factory.AuthorityObject.Crs found => (found) | _ => default : (Gen.iso19111.model.Crs α))
  if (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) crs found Gen.iso19111.equiv.Equivalence.Equivalent) = true)) ∧ (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_db (α := α) crs found context.db) = true)) then
    return (← none)
  Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) found) 0)

def Gen.iso19111.factory.find_ops_in_registry_direct_to {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (target : (Gen.iso19111.model.Crs α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let boxes := (extents.source.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)), extents.target.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)))
  let mut ids := (Gen.iso19111.model.Crs.identifiers (α := α) target).map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
  if ids.isEmpty = true then
    ids := ids ++ ((Gen.iso19111.factory.registry_identity (α := α)) target context).toArray
  for (target_auth, target_code) in ids do
    let (target_auth'1, target_code'2) := (target_auth, target_code)
    if target_auth'1.isEmpty = true then
      continue
    let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
    let t'3 ← (Gen.iso19111.factory.candidate_authorities (α := α)) context.db context.authority target_auth'1 target_auth'1
    for authority in t'3 do
      let search := match context.superseded with | Gen.iso19111.factory.SupersededOperations.Discard => Gen.iso19111.factory.RegistrySearch.IntoTarget | Gen.iso19111.factory.SupersededOperations.Keep => Gen.iso19111.factory.RegistrySearch.IntoTargetKeepingSuperseded
      let t'4 ← (Gen.iso19111.factory.operations_between (α := α)) context.db authority ("", "") (target_auth'1, target_code'2) boxes search (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context)
      let mut found := t'4
      if (Gen.iso19111.factory.CoordinateOperationContext.discards_missing_grids (α := α) context) = true then
        let t'5 ← (Gen.iso19111.factory.retain_available_grids (α := α)) context found
        found := t'5
      res := res ++ found
      if authority = "PROJ" then
        continue
      if ¬ (res.isEmpty = true) then
        return ((Gen.iso19111.factory.filter_and_sort (α := α)) res context extents).operations
  return #[]

def Gen.iso19111.factory.remove_uninteresting_ops {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let mut keep : (Array Bool) := #[]
  let mut last : (Option ((Gen.iso19111.model.CoordinateOperation α) × (Option (Gen.iso19111.model.ObjectDomain α)) × α × Int)) := none
  for operation in operations do
    let accuracy := (Gen.iso19111.compound.get_accuracy (α := α)) operation
    let extent := (Gen.iso19111.factory.operation_extent (α := α)) operation
    let steps := if (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation).isEmpty = true then ((Gen.iso19111.factory.transformation_step_count (α := α)) operation) else (1 : Int)
    match last with
    | some (last_operation, last_extent, last_accuracy, last_steps) =>
      if (Gen.iso19111.model.CoordinateOperation.is_equivalent_to (α := α) last_operation operation) = true then
        keep := keep.push false
        continue
      let same_extent := match (extent, last_extent) with | (none, none) => true | (some current, some previous) => ((Gen.iso19111.factory.extent_contains (α := α)) current previous) && ((Gen.iso19111.factory.extent_contains (α := α)) previous current) | _ => false
      if ((((accuracy ≥ last_accuracy) ∧ (last_accuracy ≥ (0.0 : α))) ∨ ((accuracy < (0.0 : α)) ∧ (last_accuracy ≥ (0.0 : α)))) ∧ (same_extent = true)) ∧ (steps > last_steps) then
        keep := keep.push false
        continue
    | _ =>
      pure ()
    keep := keep.push true
    last := some (operation, extent, accuracy, steps)
  return (operations.zip keep).filterMap (fun ((operation, keep'3) : ((Gen.iso19111.model.CoordinateOperation α) × Bool)) => if keep'3 then some operation else none)

def Gen.iso19111.factory.CoordinateOperationFactory.registry_operations {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if context.registry ≠ Gen.iso19111.factory.RegistryUse.Database then
    return #[]
  let (some source_id, some target_id) := ((Gen.iso19111.factory.registry_identity (α := α)) source context, (Gen.iso19111.factory.registry_identity (α := α)) target context)
    | return #[]
  let (source_extent, target_extent) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target
  let boxes := (source_extent.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)), target_extent.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)))
  (Gen.iso19111.factory.direct_registry_operations (α := α)) context (source_id.1, source_id.2) (target_id.1, target_id.2) boxes

end ProjModel
