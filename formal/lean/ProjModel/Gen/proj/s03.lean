-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.file_api.s01
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.network_cache.s01
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.proj.ProjBuilder (α : Type) where
  net : (Gen.network.GridContext α)
deriving Inhabited

@[nospecialize] def Gen.proj.ProjBuilder.ca_bundle_path {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Option String) :=
  Option.map (fun (x__ : String) => x__) (Gen.network.GridContext.ca_bundle' (α := α) self.net)

@[nospecialize] def Gen.proj.ProjBuilder.clear_file_finder {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  let t'2 := Gen.network.GridContext.clear_file_finder (α := α) self.net
  self := ({ self with net := t'2 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.clear_grid_cache {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Except Gen.proj.ProjError Unit) := do
  if ¬ (self.net.cache_enabled = true) then
    return ()
  Except.mapError (fun (_ : Gen.outside.IoError) => Gen.proj.ProjError.Path) ((Gen.network_cache.clear (α := α)) (Gen.network.GridContext.cache_settings (α := α) self.net).path)

@[nospecialize] def Gen.proj.ProjBuilder.clear_user_writable_directory {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  let t'2 := Gen.network.GridContext.clear_cache_dir (α := α) self.net
  self := ({ self with net := t'2 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.create_user_directory {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Except Gen.proj.ProjError Unit) :=
  (let path := Gen.network.GridContext.cache_directory (α := α) self.net; Except.mapError (fun (_ : Gen.outside.IoError) => Gen.proj.ProjError.Path) ((Gen.network.create_directory_all (α := α)) self.net path))

@[noinline, nospecialize] def Gen.proj.ProjBuilder.download_file.hit {α : Type} [Num α] (a0 : (Gen.proj.ProjBuilder α)) (a1 : String) (a2 : Gen.proj.TtlSetting) (a3 : (Option ((Gen.proj.ProjBuilder α) → α → Bool))) : (Except Gen.proj.ProjError Unit) :=
  dbgTrace "opaque proj::ProjBuilder::download_file" fun _ => default
@[implemented_by Gen.proj.ProjBuilder.download_file.hit] opaque Gen.proj.ProjBuilder.download_file {α : Type} [Num α] (a0 : (Gen.proj.ProjBuilder α)) (a1 : String) (a2 : Gen.proj.TtlSetting) (a3 : (Option ((Gen.proj.ProjBuilder α) → α → Bool))) : (Except Gen.proj.ProjError Unit)

@[nospecialize] def Gen.proj.ProjBuilder.enable_network {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (enable : Bool) : (Except Gen.proj.ProjError (Int × (Gen.proj.ProjBuilder α))) := do
  let mut self := self
  self := ({ self with net := ({ self.net with enabled := enable } : (Gen.network.GridContext α)) } : (Gen.proj.ProjBuilder α))
  return (if (enable && (Gen.network.GridContext.network_possible (α := α) self.net)) then (1 : Int) else 0, self)

@[nospecialize] def Gen.proj.ProjBuilder.get_url_endpoint {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Except Gen.proj.ProjError String) :=
  .ok self.net.endpoint

@[nospecialize] def Gen.proj.ProjBuilder.set_grid_cache_enabled {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (mode : Gen.proj.GridCacheMode) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) := do
  let mut self := self
  self := ({ self with net := ({ self.net with cache_enabled := decide (mode = Gen.proj.GridCacheMode.Enabled) } : (Gen.network.GridContext α)) } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.grid_cache_enable {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (enable : Bool) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) := do
  let mut self := self
  let t'3 := Gen.proj.ProjBuilder.set_grid_cache_enabled (α := α) self (if enable = true then Gen.proj.GridCacheMode.Enabled else Gen.proj.GridCacheMode.Disabled)
  match t'3 with
  | .ok t'2 =>
    self := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return self

@[nospecialize] def Gen.proj.ProjBuilder.grid_cache_path {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : String :=
  (Gen.network.GridContext.cache_settings (α := α) self.net).path

@[nospecialize] def Gen.proj.ProjBuilder.network_enabled {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : Bool :=
  self.net.enabled

@[nospecialize] def Gen.proj.ProjBuilder.replace_search_paths {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (paths : (Array String)) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  let t'2 := Gen.network.GridContext.replace_search_paths (α := α) self.net paths
  self := ({ self with net := t'2 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.reset_grid_records {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  let t'2 := Gen.network.GridContext.reset_grid_info (α := α) self.net
  self := ({ self with net := t'2 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.search_paths {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Array String) :=
  Gen.network.GridContext.added_search_paths (α := α) self.net

@[nospecialize] def Gen.proj.ProjBuilder.set_ca_bundle_path {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (path : String) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) := do
  let mut self := self
  let path'1 := path
  let t'2 ← Rs.okOr (some path'1) Gen.proj.ProjError.Path
  let text := t'2
  if (Rs.contains text (Rs.pChar '\x00')) = true then
    throw Gen.proj.ProjError.Path
  let t'4 := Gen.network.GridContext.set_ca_bundle (α := α) self.net path'1
  self := ({ self with net := t'4 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_file_api {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (api : (Gen.file_api.FileApi α)) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  let t'2 := Gen.network.GridContext.set_file_api (α := α) self.net api
  self := ({ self with net := t'2 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_file_finder {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (finder : (String → (Option String))) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  let t'2 := Gen.network.GridContext.set_file_finder (α := α) self.net (Gen.network.FileFinder.mk finder)
  self := ({ self with net := t'2 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_grid_cache_max_size_mb {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (megabytes : (Option Int)) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) := do
  let mut self := self
  self := ({ self with net := ({ self.net with cache_max_bytes := match megabytes with | none => none | some 0 => ((((Gen.outside.var (α := α)) "PROJ_GRID_CACHE_MAX_SIZE_BYTES").toOption.filter (fun (value : String) => !value.isEmpty)).bind (fun (value : String) => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim value)).toOption)).filter (fun (bytes : Int) => decide (bytes > (0 : Int))) | some mb => some ((mb * (1024 : Int)) * (1024 : Int)) } : (Gen.network.GridContext α)) } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_grid_cache_path {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (path : String) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) := do
  let mut self := self
  self := ({ self with net := ({ self.net with cache_path := some path } : (Gen.network.GridContext α)) } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_grid_cache_ttl {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (ttl : Gen.proj.GridCacheTtl) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) := do
  let mut self := self
  self := ({ self with net := ({ self.net with cache_ttl_seconds := match ttl with | Gen.proj.GridCacheTtl.Never => (-1 : Int) | Gen.proj.GridCacheTtl.Seconds seconds => seconds } : (Gen.network.GridContext α)) } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_init_rules {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (rules : Gen.iso19111.json.InitRules) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  self := ({ self with net := ({ self.net with init_rules := some rules } : (Gen.network.GridContext α)) } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_network_callbacks {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (callbacks : (Gen.network.NetworkCallbacks α)) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  let t'2 := Gen.network.GridContext.set_callbacks (α := α) self.net ((Gen.network.Callbacks.new (α := α)) callbacks)
  self := ({ self with net := t'2 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_search_paths {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (newpath : String) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) := do
  let mut self := self
  let path := newpath
  let t'1 ← Rs.okOr (some path) Gen.proj.ProjError.Path
  let text := t'1
  if (Rs.contains text (Rs.pChar '\x00')) = true then
    throw Gen.proj.ProjError.Path
  let t'3 := Gen.network.GridContext.push_search_path (α := α) self.net path
  self := ({ self with net := t'3 } : (Gen.proj.ProjBuilder α))
  return self

@[noinline, nospecialize] def Gen.proj.ProjBuilder.set_url_endpoint.hit {α : Type} [Num α] (a0 : (Gen.proj.ProjBuilder α)) (a1 : String) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) :=
  dbgTrace "opaque proj::ProjBuilder::set_url_endpoint" fun _ => default
@[implemented_by Gen.proj.ProjBuilder.set_url_endpoint.hit] opaque Gen.proj.ProjBuilder.set_url_endpoint {α : Type} [Num α] (a0 : (Gen.proj.ProjBuilder α)) (a1 : String) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α))

@[nospecialize] def Gen.proj.ProjBuilder.set_user_directory_path {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (path : String) : (Gen.proj.ProjBuilder α) := Id.run do
  let mut self := self
  let t'2 := Gen.network.GridContext.set_cache_dir (α := α) self.net path
  self := ({ self with net := t'2 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.set_user_writable_directory {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (path : String) : (Except Gen.proj.ProjError (Gen.proj.ProjBuilder α)) := do
  let mut self := self
  let path'1 := path
  let t'2 ← Rs.okOr (some path'1) Gen.proj.ProjError.Path
  let text := t'2
  if (Rs.contains text (Rs.pChar '\x00')) = true then
    throw Gen.proj.ProjError.Path
  let t'3 ← Except.mapError (fun (_ : Gen.outside.IoError) => Gen.proj.ProjError.Path) ((Gen.network.create_directory_all (α := α)) self.net path'1)
  let t'5 := Gen.network.GridContext.set_cache_dir (α := α) self.net path'1
  self := ({ self with net := t'5 } : (Gen.proj.ProjBuilder α))
  return self

@[nospecialize] def Gen.proj.ProjBuilder.user_writable_directory {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : String :=
  Gen.network.GridContext.cache_directory (α := α) self.net

@[nospecialize] def Gen.proj.ProjBuilder.within {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.proj.ProjBuilder α)) (body : (Unit → T')) : T' :=
  ((Gen.network.with_context (α := α)) self.net body : T')

end ProjModel
