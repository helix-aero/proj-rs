-- Written by formal/extract from src/iso19111/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.niche.parametric_unit {α : Type} [Num α] (name : String) (factor : α) : (Gen.iso19111.model.UnitOfMeasure α) :=
  (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor Gen.iso19111.model.UnitKind.Parametric

end ProjModel
