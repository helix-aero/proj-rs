-- Written by formal/extract from src/projections/tmerczoned.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.tmerczoned.KEYS {α : Type} [Num α] : (Array String) :=
  #["width"]

@[nospecialize] def Gen.projections.tmerczoned.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "tmerczoned" then (some (Gen.projections.tmerczoned.KEYS (α := α) : (Array String))) else none

end ProjModel
