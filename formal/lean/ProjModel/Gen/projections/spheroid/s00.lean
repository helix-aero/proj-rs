-- Written by formal/extract from src/projections/spheroid.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.spheroid.KEYS {α : Type} [Num α] : (Array String) :=
  #[]

@[nospecialize] def Gen.projections.spheroid.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "geoc" then (some (Gen.projections.spheroid.KEYS (α := α) : (Array String))) else none

end ProjModel
