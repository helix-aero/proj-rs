-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.normalize.s12

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.normalize_for_visualization {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  (Gen.iso19111.normalize.normalize_for_visualization (α := α)) self

end ProjModel
