-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.suggest.s17

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.suggested_operation_xyz {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (coord : (α × α × α)) : (Except Gen.iso19111.model.FactoryError (Option Int)) :=
  (Gen.iso19111.suggest.suggested_forward (α := α)) operations source coord

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.suggested_operation {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (coord : (α × α)) : (Except Gen.iso19111.model.FactoryError (Option Int)) :=
  Gen.iso19111.factory.CoordinateOperationFactory.suggested_operation_xyz (α := α) self operations source (coord.1, coord.2, (0.0 : α))

end ProjModel
