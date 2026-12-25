-- Written by formal/extract from src/gridpath.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.network.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gridpath.known_available {α : Type} [Num α] (name : String) : Bool :=
  ((Gen.gridpath.resolve (α := α)) name).isSome || ((Gen.network.decide_download (α := α)) name).isSome

end ProjModel
