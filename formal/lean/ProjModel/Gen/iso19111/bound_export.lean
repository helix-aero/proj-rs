-- Written by formal/extract from src/iso19111/bound_export.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.bound_export

def TAIL {α : Type} [Num α] : String :=
  " +no_defs +type=crs"

def renamed {α : Type} [Num α] (grid : String) (renames : (Array (String × String))) : String :=
  (Option.map (fun ((_, to) : (String × String)) => to) (renames.find? (fun ((from', _) : (String × String)) => decide (from' = grid)))).getD grid

end Gen.iso19111.bound_export

end ProjModel
