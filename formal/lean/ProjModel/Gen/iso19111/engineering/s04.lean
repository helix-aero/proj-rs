-- Written by formal/extract from src/iso19111/engineering.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

opaque Gen.iso19111.engineering.through_registered_crs {α : Type} [Num α] (a0 : Gen.iso19111.factory.CoordinateOperationFactory) (a1 : (Gen.iso19111.model.Crs α)) (a2 : (Gen.iso19111.model.Crs α)) (a3 : (Gen.iso19111.factory.Epochs α)) (a4 : (Gen.iso19111.factory.CoordinateOperationContext α)) (a5 : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))

end ProjModel
