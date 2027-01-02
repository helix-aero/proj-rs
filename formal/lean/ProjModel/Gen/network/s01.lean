-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_info.s00
import ProjModel.Gen.network.s00
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.network_chunks.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network.Callbacks (α : Type) where
  imp : (Gen.network.NetworkCallbacks α)
  chunks : Gen.network_chunks.ChunkCache
deriving Inhabited

@[nospecialize] def Gen.network.DEFAULT_CACHE_TTL_SECONDS {α : Type} [Num α] : Int :=
  (Gen.network_cache.DEFAULT_TTL_SECONDS (α := α) : Int)

@[nospecialize] def Gen.network.nonempty_env {α : Type} [Num α] (key : String) : (Option String) :=
  ((Gen.outside.var (α := α)) key).toOption.filter (fun (value : String) => !value.isEmpty)

@[nospecialize] def Gen.network.old_grid_filename {α : Type} [Num α] (name : String) : (Option String) := do
  if (¬ (((Gen.network.plain_name (α := α)) name) = true)) ∨ (¬ ((Rs.contains name (Rs.pStr ".tif")) = true)) then
    return (← none)
  let connection := Gen.outside.embedded (α := α)
  let t'1 ← (Gen.outside.Connection.prepare_cached (α := α) connection "SELECT old_proj_grid_name FROM grid_alternatives WHERE proj_grid_name = ?1").toOption
  let statement := t'1
  let t'2 ← (Gen.outside.Statement.query_row (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text_opt (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Option String))).toOption
  let old := t'2
  old.filter (fun (old'3 : String) => !old'3.isEmpty)

@[nospecialize] def Gen.network.proj_grid_filename {α : Type} [Num α] (name : String) : (Option String) := do
  if ¬ (((Gen.network.bare_short_name (α := α)) name) = true) then
    return (← none)
  let connection := Gen.outside.embedded (α := α)
  let t'1 ← (Gen.outside.Connection.prepare_cached (α := α) connection "SELECT proj_grid_name FROM grid_alternatives WHERE old_proj_grid_name = ?1 AND proj_grid_name <> ''").toOption
  let statement := t'1
  (Gen.outside.Statement.query_row (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError String)).toOption

@[nospecialize] def Gen.network.Callbacks.imp' {α : Type} [Num α] (self : (Gen.network.Callbacks α)) : (Gen.network.NetworkCallbacks α) :=
  self.imp

@[nospecialize] def Gen.network.cache_file_name_for {α : Type} [Num α] (url : String) (name : String) : (Option String) :=
  if ((Gen.network.is_http (α := α)) name) = true then ((Gen.network.cache_file_name (α := α)) url) else (let file := ((Gen.network.proj_grid_filename (α := α)) name).getD name; (Gen.network.cache_file_name (α := α)) file)

@[nospecialize] def Gen.network.direct_url {α : Type} [Num α] (name : String) : (Option String) := do
  let connection := Gen.outside.embedded (α := α)
  let t'1 ← (Gen.outside.Connection.prepare_cached (α := α) connection "SELECT url, direct_download FROM grid_alternatives WHERE proj_grid_name = ?1 OR old_proj_grid_name = ?1 LIMIT 1").toOption
  let statement := t'1
  let t'2 ← (Gen.outside.Statement.query_row (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text_opt (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Option String))).toOption
  let url := t'2
  let t'3 ← (Gen.outside.Statement.query_row (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_int_opt (α := α) row (1 : Int)) : (Except Gen.outside.SqlError (Option Int))).toOption
  let direct := t'3
  let asked := some (1 : Int)
  if direct = asked then
    url.filter (fun (value : String) => !value.isEmpty)
  else
    none

@[nospecialize] def Gen.network.Callbacks.new {α : Type} [Num α] (imp : (Gen.network.NetworkCallbacks α)) : (Gen.network.Callbacks α) :=
  ({ imp := imp, chunks := (default : Gen.network_chunks.ChunkCache) } : (Gen.network.Callbacks α))

@[nospecialize] def Gen.network.builtin_callbacks {α : Type} [Num α] : (Gen.network.Callbacks α) :=
  (Gen.network.Callbacks.new (α := α)) (Gen.network.NoNetwork.toNetworkCallbacks (α := α) Gen.network.NoNetwork.mk)

@[nospecialize] def Gen.network.look_up_before_open {α : Type} [Num α] (name : String) (look_up : (String → Unit)) : (Option String) := Id.run do
  if (((Gen.network.is_http (α := α)) name) = true) ∨ (((Gen.network.is_explicit_path (α := α)) name) = true) then
    return none
  let renamed := if (Rs.contains name (Rs.pStr ".tif")) = true then none else ((Gen.network.proj_grid_filename (α := α)) name)
  let renamed'1 := renamed.getD name
  return some renamed'1

@[nospecialize] def Gen.network.http_get_validated {α : Type} [Num α] (u_url : String) : (Option Gen.network_cache.Fetched) :=
  none

@[nospecialize] def Gen.network.Callbacks.fmt {α : Type} [Num α] (self : (Gen.network.Callbacks α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "Callbacks"
  .ok ()
  return f

end ProjModel
