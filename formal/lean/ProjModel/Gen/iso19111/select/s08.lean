-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gridpath.s07
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s07
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.network.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.select.grid_descriptions {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (names : (Array String)) (known : Gen.iso19111.factory.GridAvailabilityUse) (endpoint : String) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.GridDescription)) := do
  let mut found : (Array Gen.iso19111.factory.GridDescription) := #[]
  for short_name in names do
    let t'1 ← Gen.iso19111.factory.DatabaseContext.grid_lookup (α := α) db short_name known
    let mut info := t'1.info
    info := ({ info with url := (Gen.iso19111.select.endpoint_url (α := α)) endpoint info.url } : Gen.iso19111.factory.GridInfo)
    if ¬ ((found.any (fun (grid : Gen.iso19111.factory.GridDescription) => decide (grid.short_name = short_name))) = true) then
      found := found.push ({ short_name := short_name, info := info } : Gen.iso19111.factory.GridDescription)
  found := Rs.sortBy (fun (a : Gen.iso19111.factory.GridDescription) (b : Gen.iso19111.factory.GridDescription) => Rs.cmpS a.short_name b.short_name) found
  return found

@[nospecialize] def Gen.iso19111.select.sort_grids {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) : (Array Gen.iso19111.factory.GridDescription) := Id.run do
  let mut parameters : (Array String) := #[]
  let t'2 := Gen.iso19111.select.collect_file_parameters (α := α) operation parameters
  parameters := t'2
  if names = Gen.iso19111.factory.AlternativeGridNames.Proj then
    for t'4 in Rs.rangeI 0 (Int.ofNat parameters.size) do
      let t'7 := t'4
      match Gen.iso19111.factory.DatabaseContext.proj_grid_alternative (α := α) db (Rs.idx parameters t'7) with
      | .ok (some (proj, _)) =>
        parameters := Rs.setIdx parameters t'7 proj
      | _ =>
        pure ()
  return ((Gen.iso19111.select.grid_descriptions (α := α)) db parameters availability "").toOption.getD default

@[nospecialize] def Gen.iso19111.select.missing_grid_message {α : Type} [Num α] (name : String) (grids : (Array String)) : String := Id.run do
  let mut message := "Attempt to use coordinate operation " ++ name ++ " failed."
  for grid in grids.filter (fun (grid : String) => !((Gen.gridpath.known_available (α := α)) grid)) do
    message := message ++ (" Grid " ++ grid ++ " is not available. Consult https://proj.org/resource_files.html for guidance.")
  return message

@[nospecialize] def Gen.iso19111.select.grid_serves {α : Type} [Num α] (grid : String) : Bool :=
  ((Gen.gridpath.known_available (α := α)) grid) || (Rs.startsWith grid (Rs.pChar '@'))

@[nospecialize] def Gen.iso19111.select.first_instantiable {α : Type} [Num α] (ranked : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α)))) (policy : Gen.iso19111.alternatives.BestPolicy) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) := Id.run do
  let mut ranked := ranked
  let serves := fun ((operation, characteristics) : ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) => (let grids := ((Gen.iso19111.select.proj_grids (α := α)) operation db).toOption.getD ((Gen.iso19111.select.grid_names (α := α)) operation); characteristics.exportable && (grids.all (fun (grid : String) => (Gen.iso19111.select.grid_serves (α := α)) grid)))
  let reruns := (decide (policy = Gen.iso19111.alternatives.BestPolicy.Warn)) && (!(Gen.network.active_or_environment (α := α)).enabled)
  let kept := (if reruns then some ((ranked.findIdx? serves).map Int.ofNat) else none).join
  let t'1 := Rs.slice ranked 0 (kept.getD (0 : Int))
  ranked := Rs.slice ranked 0 0 ++ Rs.slice ranked (kept.getD (0 : Int)) (Int.ofNat ranked.size)
  ranked := Rs.slice ranked 0 (1 : Int)
  return ranked

end ProjModel
