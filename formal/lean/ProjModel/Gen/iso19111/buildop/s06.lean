-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.step_operation {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  if (Gen.iso19111.model.ConcatenatedStep.is_reverse (α := α) step) = true then (Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)) else (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)

end ProjModel
