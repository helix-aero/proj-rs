-- Written by formal/extract from src/projections/sch.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sch.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "sch" then (some #["plat_0", "plon_0", "phdg_0", "h_0"]) else none

end ProjModel
