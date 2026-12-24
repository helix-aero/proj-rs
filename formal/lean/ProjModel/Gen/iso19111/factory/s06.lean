-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s05
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.factory.has_perfect_accuracy_result {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extent1 : (Option (Gen.iso19111.model.ObjectDomain α))) (extent2 : (Option (Gen.iso19111.model.ObjectDomain α))) : Bool := Id.run do
  let mut strict := context
  strict := ({ strict with spatial_criterion := Gen.iso19111.factory.SpatialCriterion.StrictContainment } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let extents := (Gen.iso19111.factory.SortExtents.new (α := α)) strict extent1 extent2
  return ((Gen.iso19111.factory.filtered_indices (α := α)) operations strict extents).1.any (fun (index : Int) => decide (Num.eq ((Gen.iso19111.compound.get_accuracy (α := α)) (Rs.idx operations index)) (0.0 : α)))

def Gen.iso19111.factory.ends_with_perfect_registry_result {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool :=
  (let (source_extent, target_extent) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target; (Gen.iso19111.factory.has_perfect_accuracy_result (α := α)) operations context source_extent target_extent)

def Gen.iso19111.factory.accuracy_allowed {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (desired : α) : Bool := Id.run do
  if Num.eq desired (0.0 : α) then
    return true
  return decide ((0.0 : α) ≤ ((Gen.iso19111.compound.get_accuracy (α := α)) operation)) && decide (((Gen.iso19111.compound.get_accuracy (α := α)) operation) ≤ desired)

end ProjModel
