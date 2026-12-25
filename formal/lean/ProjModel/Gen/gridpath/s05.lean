-- Written by formal/extract from src/gridpath.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.datadir.s00
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.datadir.s03
import ProjModel.Gen.gridpath.s00
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gridpath.locate {α : Type} [Num α] (name : String) : (Option String) := Id.run do
  let name'1 := ((Gen.gridpath.strip_cdn (α := α)) name).getD name
  if ((Gen.network.is_http (α := α)) name'1) = true then
    return none
  let ctx := Gen.network.context (α := α)
  let api := Gen.network.GridContext.file_api' (α := α) ctx
  let api'2 := api
  return Gen.datadir.Lookup.find (α := α) ((Gen.datadir.Lookup.of (α := α)) ctx) name'1 (fun (path : String) => (Gen.network.is_file_with (α := α)) api'2 path)

@[nospecialize] def Gen.gridpath.resolve {α : Type} [Num α] (name : String) : (Option String) :=
  (((Gen.gridpath.locate (α := α)) name).or (do
          if (((((Gen.datadir.is_tilde_slash (α := α)) name) = true) ∨ (((Gen.datadir.is_rel_or_absolute_filename (α := α)) name) = true)) ∨ (((Gen.network.is_http (α := α)) name) = true)) ∨ (name = "proj.db") then
            return (← none)
          let mut t'1 : String := default
          if (Rs.contains name (Rs.pStr ".tif")) = true then
            let t'2 ← (Gen.network.old_grid_filename (α := α)) name
            t'1 := t'2
          else
            let t'3 ← (Gen.network.proj_grid_filename (α := α)) name
            t'1 := t'3
          let alternate := t'1
          if alternate = name then
            none
          else
            (Gen.gridpath.locate (α := α)) alternate))

end ProjModel
