-- Written by formal/extract from src/iso19111/bound_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_export.horizontal_grids {α : Type} [Num α] (hub : (Gen.iso19111.model.Crs α)) (transformation : (Option (Gen.iso19111.model.Transformation α))) : (Option String) := do
  if ¬ ((Rs.eqIgnoreCase (Gen.iso19111.model.Crs.name (α := α) hub) "WGS 84") = true) then
    return (← none)
  let t'1 ← transformation
  Gen.iso19111.model.Transformation.nadgrids_filename (α := α) t'1

end ProjModel
