-- Written by formal/extract from src/projections/globe.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.globe.ROUNDING {α : Type} [Num α] : α :=
  (1.0e-9 : α)

end ProjModel
