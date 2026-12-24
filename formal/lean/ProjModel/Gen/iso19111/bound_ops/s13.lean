-- Written by formal/extract from src/iso19111/bound_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s12
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.bound_ops.concatenate {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  (Gen.iso19111.compound.compute_metadata (α := α)) operations context

end ProjModel
