-- Written by formal/extract from src/projections/webmerc_batch.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.webmerc_batch.CHUNK {α : Type} [Num α] : Int :=
  (256 : Int)

end ProjModel
