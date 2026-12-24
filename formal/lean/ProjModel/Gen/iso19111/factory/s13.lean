-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s11
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s12

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.factory.select_candidates {α : Type} [Num α] (found : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source target
  let mut filtered := (Gen.iso19111.factory.filter_and_sort (α := α)) found context extents
  let t'1 := filtered.operations
  filtered := ({ filtered with operations := default } : (Gen.iso19111.factory.Filtered α))
  let sorted := (Gen.iso19111.select.sort_candidates (α := α)) t'1 context.db source target context.grid_availability (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context) extents
  let sorted'2 := (Gen.iso19111.factory.remove_synthetic_null_transforms (α := α)) sorted filtered
  let sorted'3 := (Gen.iso19111.factory.remove_uninteresting_ops (α := α)) sorted'2
  let sorted'4 := (Gen.iso19111.factory.remove_duplicate_ops (α := α)) sorted'3 context.db
  return (Gen.iso19111.factory.remove_synthetic_null_transforms (α := α)) sorted'4 filtered

end ProjModel
