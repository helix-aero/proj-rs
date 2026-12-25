-- Written by formal/extract from src/iso19111/coordinate_metadata.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.crs_ops.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := do
  if (Gen.iso19111.model.Crs.is_dynamic_with (α := α) crs Gen.iso19111.crs_ops.Wgs84Dynamic.Static) = true then
    throw (Gen.iso19111.model.FactoryError.Invalid "Coordinate epoch should be provided for a dynamic CRS")
  return ({ crs := crs, epoch := none } : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))

end ProjModel
