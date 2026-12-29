-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_info.s00
import ProjModel.Gen.grid_info.s01
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.network.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.factory.DatabaseContext.grid_lookup.Cycle (α : Type) [Num α] where
  iso19111_factory_DatabaseContext_grid_lookup : ∀ (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse), (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.GridLookup)
  iso19111_factory_DatabaseContext_look_for_grid_uncached : ∀ (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse) (endpoint : String), (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.GridLookup)
  iso19111_factory_DatabaseContext_open_resource_file : ∀ (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String), (Option String)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.grid_lookup.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.DatabaseContext.grid_lookup.Cycle α) (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.GridLookup) := do
  if name = "null" then
    return ({ in_database := true, info := ({ full_name := "", package_name := "", url := "", direct_download := false, open_license := true, available := true } : Gen.iso19111.factory.GridInfo) } : Gen.iso19111.factory.GridLookup)
  let ctx := Gen.network.context (α := α)
  let key := ({ name := name, network := ctx.enabled, known := decide (known = Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable) } : Gen.grid_info.GridKey)
  match Gen.grid_info.GridInfoCache.get (α := α) (Gen.network.GridContext.grid_info' (α := α) ctx) key with
  | some found =>
    return found
  | _ =>
    pure ()
  let ticket := Gen.grid_info.GridInfoCache.ticket (α := α) (Gen.network.GridContext.grid_info' (α := α) ctx)
  let t'1 ← (rec' ()).iso19111_factory_DatabaseContext_look_for_grid_uncached self name known ctx.endpoint
  let lookup := t'1
  return lookup

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.look_for_grid_uncached.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.DatabaseContext.grid_lookup.Cycle α) (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse) (endpoint : String) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.GridLookup) := do
  let known'1 := decide (known = Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable)
  let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT grid_packages.package_name, grid_alternatives.url, grid_packages.url, grid_alternatives.open_license, grid_packages.open_license, grid_alternatives.direct_download, grid_packages.direct_download, grid_alternatives.proj_grid_name, grid_alternatives.old_proj_grid_name FROM grid_alternatives LEFT JOIN grid_packages ON grid_alternatives.package_name = grid_packages.package_name WHERE proj_grid_name = ? OR old_proj_grid_name = ?" #[name, name]
  let rows := t'2
  let some row := Rs.getO rows 0
    | let opened := (rec' ()).iso19111_factory_DatabaseContext_open_resource_file self name
      let available := opened.isSome
      let mut full_name : String := opened.getD default
      let mut url : String := ""
      if ((Rs.startsWith full_name (Rs.pStr "http://")) = true) ∨ ((Rs.startsWith full_name (Rs.pStr "https://")) = true) then
        let t'3 := full_name
        full_name := default
        url := t'3
      return ({ in_database := false, info := ({ full_name := full_name, package_name := "", url := url, direct_download := false, open_license := false, available := available } : Gen.iso19111.factory.GridInfo) } : Gen.iso19111.factory.GridLookup)
  let package_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))
  let mut url := if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (1 : Int))) = true then (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) else (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
  let open_license := (Gen.iso19111.factory.license_flag (α := α)) (Rs.idx row (3 : Int)) (Rs.idx row (4 : Int))
  let direct_download := (Gen.iso19111.factory.license_flag (α := α)) (Rs.idx row (5 : Int)) (Rs.idx row (6 : Int))
  let proj_grid_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))
  let old_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))
  let mut full_name : String := ""
  let mut available := false
  if (proj_grid_name ≠ old_name) ∧ (old_name = name) then
    match (Gen.gridpath.resolve (α := α)) proj_grid_name with
    | some path =>
      available := true
      full_name := path
    | _ =>
      pure ()
  let known_grid := (!package_name.isEmpty) || ((!url.isEmpty) && open_license)
  if ((¬ (available = true)) ∧ (known'1 = true)) ∧ (known_grid = true) then
    match ((Gen.grid_info.with_network_off (α := α)) (fun (_ : Unit) => (Gen.gridpath.resolve (α := α)) name) : (Option String)) with
    | some path =>
      full_name := path
    | _ =>
      pure ()
    available := true
  match Rs.stripPrefix url (Rs.pStr "https://cdn.proj.org/") with
  | some rest =>
    if ¬ (endpoint.isEmpty = true) then
      let separator := if (Rs.endsWith endpoint (Rs.pChar '/')) = true then "" else "/"
      url := endpoint ++ separator ++ rest
  | _ =>
    pure ()
  if ¬ (available = true) then
    match (rec' ()).iso19111_factory_DatabaseContext_open_resource_file self name with
    | some opened =>
      available := true
      full_name := opened
    | _ =>
      pure ()
  return ({ in_database := true, info := ({ full_name := full_name, package_name := package_name, url := url, direct_download := direct_download, open_license := open_license, available := available } : Gen.iso19111.factory.GridInfo) } : Gen.iso19111.factory.GridLookup)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.open_resource_file.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.DatabaseContext.grid_lookup.Cycle α) (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Option String) := Id.run do
  match (Gen.gridpath.resolve (α := α)) name with
  | some path =>
    return some path
  | _ =>
    pure ()
  return ((Gen.network.open_remote_grid_with (α := α)) name (fun (renamed : String) => (Id.run do
          let u_ignored := (rec' ()).iso19111_factory_DatabaseContext_grid_lookup self renamed Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable
          return ())))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.grid_lookup.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.factory.DatabaseContext.grid_lookup.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_factory_DatabaseContext_grid_lookup := fun self name known => default
      iso19111_factory_DatabaseContext_look_for_grid_uncached := fun self name known endpoint => default
      iso19111_factory_DatabaseContext_open_resource_file := fun self name => default
    }
  | n + 1 => fun _ => {
      iso19111_factory_DatabaseContext_grid_lookup := fun self name known => Gen.iso19111.factory.DatabaseContext.grid_lookup.once (α := α) (Gen.iso19111.factory.DatabaseContext.grid_lookup.deep (α := α) n) self name known
      iso19111_factory_DatabaseContext_look_for_grid_uncached := fun self name known endpoint => Gen.iso19111.factory.DatabaseContext.look_for_grid_uncached.once (α := α) (Gen.iso19111.factory.DatabaseContext.grid_lookup.deep (α := α) n) self name known endpoint
      iso19111_factory_DatabaseContext_open_resource_file := fun self name => Gen.iso19111.factory.DatabaseContext.open_resource_file.once (α := α) (Gen.iso19111.factory.DatabaseContext.grid_lookup.deep (α := α) n) self name
    }

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.grid_lookup {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.GridLookup) :=
  Gen.iso19111.factory.DatabaseContext.grid_lookup.once (α := α) (Gen.iso19111.factory.DatabaseContext.grid_lookup.deep (α := α) Rs.loopFuel) self name known

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.look_for_grid_uncached {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse) (endpoint : String) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.GridLookup) :=
  Gen.iso19111.factory.DatabaseContext.look_for_grid_uncached.once (α := α) (Gen.iso19111.factory.DatabaseContext.grid_lookup.deep (α := α) Rs.loopFuel) self name known endpoint

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.open_resource_file {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Option String) :=
  Gen.iso19111.factory.DatabaseContext.open_resource_file.once (α := α) (Gen.iso19111.factory.DatabaseContext.grid_lookup.deep (α := α) Rs.loopFuel) self name

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.look_for_grid_info {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse) : (Except Gen.iso19111.model.FactoryError (Option Gen.iso19111.factory.GridInfo)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.grid_lookup (α := α) self name known
  let lookup := t'1
  return if lookup.in_database then some lookup.info else none

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.grid_info {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option Gen.iso19111.factory.GridInfo)) :=
  Gen.iso19111.factory.DatabaseContext.look_for_grid_info (α := α) self name Gen.iso19111.factory.GridAvailabilityUse.UseForSorting

end ProjModel
