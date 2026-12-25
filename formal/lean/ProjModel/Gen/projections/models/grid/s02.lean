-- Written by formal/extract from src/projections/models/grid.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.models.grid.s00
import ProjModel.Gen.projections.models.grid_tiff.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.grid.open_named {α : Type} [Num α] (name : String) (bytes : (Array Int)) : (Option (Gen.projections.models.grid.Grid α)) :=
  if ((Gen.projections.models.grid.name_ends (α := α)) name ".gtx") = true then ((Gen.projections.models.grid.open_gtx (α := α)) bytes) else (if (((Gen.projections.models.grid.name_ends (α := α)) name ".ct2") = true) ∨ ((#[(67 : Int), (84 : Int), (65 : Int), (66 : Int), (76 : Int), (69 : Int), (32 : Int), (86 : Int), (50 : Int)].toList.isPrefixOf bytes.toList) = true) then ((Gen.projections.models.grid.open_ctable2 (α := α)) bytes) else (if ((((Gen.projections.models.grid.name_ends (α := α)) name ".tif") = true) ∨ (((Gen.projections.models.grid.name_ends (α := α)) name ".tiff") = true)) ∨ (((Gen.projections.models.grid.is_le_tiff (α := α)) bytes) = true) then ((Gen.projections.models.grid_tiff.open_tiff (α := α)) bytes) else none))

end ProjModel
