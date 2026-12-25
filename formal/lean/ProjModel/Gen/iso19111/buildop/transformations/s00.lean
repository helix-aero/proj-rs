-- Written by formal/extract from src/iso19111/buildop/transformations.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.transformations.transformation_name {α : Type} [Num α] (source : String) (target : String) : String :=
  "Transformation from " ++ source ++ " to " ++ target

@[nospecialize] def Gen.iso19111.buildop.transformations.YEAR {α : Type} [Num α] : α :=
  (31556925.445 : α)

end ProjModel
