-- Written by formal/extract from src/iso19111/bound_export.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_export.renamed {α : Type} [Num α] (grid : String) (renames : (Array (String × String))) : String :=
  (Option.map (fun ((_, to) : (String × String)) => to) (renames.find? (fun ((from', _) : (String × String)) => decide (from' = grid)))).getD grid

@[nospecialize] def Gen.iso19111.bound_export.TAIL {α : Type} [Num α] : String :=
  " +no_defs +type=crs"

end ProjModel
