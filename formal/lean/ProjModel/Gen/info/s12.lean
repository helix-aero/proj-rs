-- Written by formal/extract from src/info.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.info.s00
import ProjModel.Gen.info.s07
import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.gridshift.public'.s11

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.info.grid_info {α : Type} [Num α] (name : String) : (Option (Gen.info.GridFileInfo α)) := do
  match (Gen.projections.gridshift.public'.VerticalShiftGridSet.open' (α := α)) name with
  | .ok set =>
    match (Gen.info.describe_grid (α := α)) name (Gen.projections.gridshift.public'.VerticalShiftGridSet.format (α := α) set) (Gen.projections.gridshift.public'.VerticalShiftGridSet.grids (α := α) set) with
    | some info =>
      return (← some info)
    | _ =>
      pure ()
  | _ =>
    pure ()
  let t'1 ← ((Gen.projections.gridshift.public'.HorizontalShiftGridSet.open' (α := α)) name).toOption
  let set := t'1
  (Gen.info.describe_grid (α := α)) name (Gen.projections.gridshift.public'.HorizontalShiftGridSet.format (α := α) set) (Gen.projections.gridshift.public'.HorizontalShiftGridSet.grids (α := α) set)

end ProjModel
