-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_info.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s09

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.factory.retain_available_grids {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut kept : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for operation in operations do
    let t'1 ← ((Gen.grid_info.with_network_off (α := α)) (fun (_ : Unit) => Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) operation context.db context.grid_availability) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.GridDescription)))
    let grids := t'1
    if (grids.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available)) = true then
      kept := kept.push operation
  return kept

def Gen.iso19111.factory.direct_registry_operations {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (String × String)) (target : (String × String)) (crs_boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 ← (Gen.iso19111.factory.candidate_authorities (α := α)) context.db context.authority source.1 target.1
  for authority in t'1 do
    let search := match context.superseded with | Gen.iso19111.factory.SupersededOperations.Discard => Gen.iso19111.factory.RegistrySearch.Both | Gen.iso19111.factory.SupersededOperations.Keep => Gen.iso19111.factory.RegistrySearch.BothKeepingSuperseded
    let t'2 ← (Gen.iso19111.factory.operations_between (α := α)) context.db authority source target crs_boxes search (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context)
    let mut operations := t'2
    if (Gen.iso19111.factory.CoordinateOperationContext.discards_missing_grids (α := α) context) = true then
      let t'3 ← (Gen.iso19111.factory.retain_available_grids (α := α)) context operations
      operations := t'3
    found := found ++ operations
    if (authority ≠ "PROJ") ∧ (¬ (found.isEmpty = true)) then
      break
  return found

def Gen.iso19111.factory.without_missing_grids {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if ¬ ((Gen.iso19111.factory.CoordinateOperationContext.discards_missing_grids (α := α) context) = true) then
    return operations
  let mut kept : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for operation in operations do
    let t'1 ← ((Gen.grid_info.with_network_off (α := α)) (fun (_ : Unit) => Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) operation context.db context.grid_availability) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.GridDescription)))
    let grids := t'1
    if (grids.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available)) = true then
      kept := kept.push operation
  return kept

end ProjModel
