-- Written by formal/extract from src/iso19111/crs_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.crs_ops.operation_has_towgs84 {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (Gen.iso19111.model.Transformation.towgs84_lenient (α := α) transformation).isSome | _ => false

end ProjModel
