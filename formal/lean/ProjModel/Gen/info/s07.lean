-- Written by formal/extract from src/info.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.info.s00
import ProjModel.Gen.info.s04
import ProjModel.Gen.info.s05
import ProjModel.Gen.network.s06
import ProjModel.Gen.projections.gridshift.public'.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.info.describe_grid {α : Type} [Num α] (name : String) (format : String) (grids : (Array (Gen.projections.gridshift.public'.Grid α))) : (Option (Gen.info.GridFileInfo α)) := do
  let t'1 ← Rs.getO grids 0
  let grid := t'1
  let extent := Gen.projections.gridshift.public'.Grid.extent (α := α) grid
  some ({ gridname := name, filename := (Gen.gridpath.resolve (α := α)) name, format := format, n_lon := Gen.projections.gridshift.public'.Grid.width (α := α) grid, n_lat := Gen.projections.gridshift.public'.Grid.height (α := α) grid, cs_lon := extent.res_x, cs_lat := extent.res_y, lower_left := ({ lon := extent.west, lat := extent.south } : (Gen.info.Corner α)), upper_right := ({ lon := extent.east, lat := extent.north } : (Gen.info.Corner α)) } : (Gen.info.GridFileInfo α))

@[nospecialize] def Gen.info.init_info {α : Type} [Num α] (name : String) : (Option Gen.info.InitInfo) := Id.run do
  if (Rs.slen name) ≤ (64 : Int) then
    match (Gen.network.find_file (α := α)) name with
    | some path =>
      return some ((Gen.info.file_init_info (α := α)) name path)
    | _ =>
      pure ()
  match name with
  | "epsg" | "EPSG" =>
    return some ((Gen.info.database_init_info (α := α)) name "EPSG")
  | "IGNF" =>
    return some ((Gen.info.database_init_info (α := α)) name "IGNF")
  | _ =>
    return none

end ProjModel
