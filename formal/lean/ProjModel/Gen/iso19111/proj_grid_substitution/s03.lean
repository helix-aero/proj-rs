-- Written by formal/extract from src/iso19111/proj_grid_substitution.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.proj_grid_substitution.epsg_method_code {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Int :=
  Gen.iso19111.model.OperationMethod.epsg_number (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)

end ProjModel
