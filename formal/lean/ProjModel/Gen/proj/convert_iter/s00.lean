-- Written by formal/extract from src/proj/convert_iter.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.convert_iter.BLOCK {α : Type} [Num α] : Int :=
  (1024 : Int)

end ProjModel
