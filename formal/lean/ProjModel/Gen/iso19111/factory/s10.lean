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

@[nospecialize] def Gen.iso19111.factory.retain_available_grids {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut kept : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for operation in operations do
    let t'1 ← ((Gen.grid_info.with_network_off (α := α)) (fun (_ : Unit) => Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) operation context.db context.grid_availability) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.GridDescription)))
    let grids := t'1
    if (grids.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available)) = true then
      kept := kept.push operation
  return kept

@[nospecialize] def Gen.iso19111.factory.without_missing_grids {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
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
