-- Written by formal/extract from src/info.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.datadir.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.info.set_module_path {α : Type} [Num α] (path : String) : String :=
  (Gen.datadir.set_module_path (α := α)) path

end ProjModel
