-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.file_api.s00
import ProjModel.Gen.file_api.s01
import ProjModel.Gen.grid_info.s00
import ProjModel.Gen.grid_info.s01
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network.FileApiHandle (α : Type) where
  f0 : (Gen.file_api.FileApi α)
deriving Inhabited

structure Gen.network.GridContext (α : Type) where
  enabled : Bool
  endpoint : String
  cache_enabled : Bool
  only_best_default : (Option Bool)
  init_rules : (Option Gen.iso19111.json.InitRules)
  cache_path : (Option String)
  cache_max_bytes : (Option Int)
  cache_ttl_seconds : Int
  cache_dir : (Option String)
  search_paths : (Array String)
  ca_bundle : (Option String)
  file_finder : (Option Gen.network.FileFinder)
  callbacks : (Option (Gen.network.Callbacks α))
  file_api : (Option (Gen.network.FileApiHandle α))
  builtin : (Option (Gen.network.Callbacks α))
  grid_info : Gen.grid_info.GridInfoCache
  hermetic : Bool
deriving Inhabited

@[nospecialize] def Gen.network.GridContext.writable_directory {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Option String) :=
  (let t'1 := self.cache_dir; match t'1 with | some dir => some dir | none => (if (self.hermetic = true) then none else (match t'1 with | none => some (Gen.datadir.user_directory (α := α)) | _ => default)) | _ => (match t'1 with | none => some (Gen.datadir.user_directory (α := α)) | _ => default))

@[nospecialize] def Gen.network.GridContext.chunk_cache {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Option Gen.network_cache.Settings) := do
  if ¬ (self.cache_enabled = true) then
    return (← none)
  let mut t'1 : String := default
  match self.cache_path with
  | some path =>
    t'1 := path
  | none =>
    let t'4 ← Gen.network.GridContext.writable_directory (α := α) self
    t'1 := Rs.pathJoin t'4 (Gen.network_cache.DEFAULT_FILE_NAME (α := α) : String)
  let path := t'1
  some ({ path := path, max_bytes := self.cache_max_bytes, ttl_seconds := self.cache_ttl_seconds } : Gen.network_cache.Settings)

@[nospecialize] def Gen.network.GridContext.defaults {α : Type} [Num α] (search_paths : (Array String)) (cache_dir : (Option String)) : (Gen.network.GridContext α) :=
  ({ enabled := false, endpoint := (Gen.network.CDN_ENDPOINT (α := α) : String), cache_enabled := true, only_best_default := none, init_rules := none, cache_path := none, cache_max_bytes := some (Gen.network.DEFAULT_CACHE_MAX_BYTES (α := α) : Int), cache_ttl_seconds := (Gen.network.DEFAULT_CACHE_TTL_SECONDS (α := α) : Int), cache_dir := cache_dir, search_paths := search_paths, ca_bundle := none, file_finder := none, callbacks := none, file_api := none, builtin := none, grid_info := (default : Gen.grid_info.GridInfoCache), hermetic := false } : (Gen.network.GridContext α))

@[nospecialize] def Gen.network.GridContext.hermetic' {α : Type} [Num α] (search_paths : (Array String)) (cache_dir : (Option String)) : (Gen.network.GridContext α) :=
  ({ ((Gen.network.GridContext.defaults (α := α)) search_paths cache_dir) with hermetic := true } : (Gen.network.GridContext α))

@[nospecialize] def Gen.network.apply_ini {α : Type} [Num α] (text : String) (ctx : (Gen.network.GridContext α)) (skip : Gen.network.IniSkip) : (Gen.network.GridContext α) := Id.run do
  let mut ctx := ctx
  for line in Rs.split text (Rs.pAny #['\n', '\r']) do
    let line'1 := Rs.trim line
    if ((line'1.isEmpty = true) ∨ ((Rs.startsWith line'1 (Rs.pChar ';')) = true)) ∨ ((Rs.startsWith line'1 (Rs.pChar '#')) = true) then
      continue
    let some (key, value) := Rs.splitOnce line'1 (Rs.pChar '=')
      | continue
    let key'2 := Rs.trim key
    let value'3 := Rs.trim value
    let t'4 := key'2
    match t'4 with
    | "cdn_endpoint" =>
      if (¬ (skip.endpoint = true)) then
        ctx := ({ ctx with endpoint := value'3 } : (Gen.network.GridContext α))
      else
        match t'4 with
        | "network" =>
          if (¬ (skip.network = true)) then
            ctx := ({ ctx with enabled := (Gen.network.truthy (α := α)) value'3 } : (Gen.network.GridContext α))
          else
            match t'4 with
            | "cache_enabled" =>
              ctx := ({ ctx with cache_enabled := (Gen.network.truthy (α := α)) value'3 } : (Gen.network.GridContext α))
            | "cache_size_MB" =>
              ctx := ({ ctx with cache_max_bytes := Option.map (fun (megabytes : Int) => Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (megabytes * ((1024 : Int) * (1024 : Int))))) ((Rs.parseInt 0 (2 ^ 64 - 1) value'3).toOption.filter (fun (megabytes : Int) => decide (megabytes > (0 : Int)))) } : (Gen.network.GridContext α))
            | "cache_ttl_sec" =>
              ctx := ({ ctx with cache_ttl_seconds := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) value'3).toOption.getD (0 : Int) } : (Gen.network.GridContext α))
            | "only_best_default" =>
              if (¬ (skip.only_best = true)) then
                ctx := ({ ctx with only_best_default := some ((Gen.network.truthy (α := α)) value'3) } : (Gen.network.GridContext α))
              else
                match t'4 with
                | _ =>
                  pure ()
            | _ =>
              match t'4 with
              | _ =>
                pure ()
        | _ =>
          match t'4 with
          | "cache_enabled" =>
            ctx := ({ ctx with cache_enabled := (Gen.network.truthy (α := α)) value'3 } : (Gen.network.GridContext α))
          | "cache_size_MB" =>
            ctx := ({ ctx with cache_max_bytes := Option.map (fun (megabytes : Int) => Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (megabytes * ((1024 : Int) * (1024 : Int))))) ((Rs.parseInt 0 (2 ^ 64 - 1) value'3).toOption.filter (fun (megabytes : Int) => decide (megabytes > (0 : Int)))) } : (Gen.network.GridContext α))
          | "cache_ttl_sec" =>
            ctx := ({ ctx with cache_ttl_seconds := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) value'3).toOption.getD (0 : Int) } : (Gen.network.GridContext α))
          | "only_best_default" =>
            if (¬ (skip.only_best = true)) then
              ctx := ({ ctx with only_best_default := some ((Gen.network.truthy (α := α)) value'3) } : (Gen.network.GridContext α))
            else
              match t'4 with
              | _ =>
                pure ()
          | _ =>
            match t'4 with
            | _ =>
              pure ()
    | _ =>
      match t'4 with
      | "network" =>
        if (¬ (skip.network = true)) then
          ctx := ({ ctx with enabled := (Gen.network.truthy (α := α)) value'3 } : (Gen.network.GridContext α))
        else
          match t'4 with
          | "cache_enabled" =>
            ctx := ({ ctx with cache_enabled := (Gen.network.truthy (α := α)) value'3 } : (Gen.network.GridContext α))
          | "cache_size_MB" =>
            ctx := ({ ctx with cache_max_bytes := Option.map (fun (megabytes : Int) => Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (megabytes * ((1024 : Int) * (1024 : Int))))) ((Rs.parseInt 0 (2 ^ 64 - 1) value'3).toOption.filter (fun (megabytes : Int) => decide (megabytes > (0 : Int)))) } : (Gen.network.GridContext α))
          | "cache_ttl_sec" =>
            ctx := ({ ctx with cache_ttl_seconds := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) value'3).toOption.getD (0 : Int) } : (Gen.network.GridContext α))
          | "only_best_default" =>
            if (¬ (skip.only_best = true)) then
              ctx := ({ ctx with only_best_default := some ((Gen.network.truthy (α := α)) value'3) } : (Gen.network.GridContext α))
            else
              match t'4 with
              | _ =>
                pure ()
          | _ =>
            match t'4 with
            | _ =>
              pure ()
      | _ =>
        match t'4 with
        | "cache_enabled" =>
          ctx := ({ ctx with cache_enabled := (Gen.network.truthy (α := α)) value'3 } : (Gen.network.GridContext α))
        | "cache_size_MB" =>
          ctx := ({ ctx with cache_max_bytes := Option.map (fun (megabytes : Int) => Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (megabytes * ((1024 : Int) * (1024 : Int))))) ((Rs.parseInt 0 (2 ^ 64 - 1) value'3).toOption.filter (fun (megabytes : Int) => decide (megabytes > (0 : Int)))) } : (Gen.network.GridContext α))
        | "cache_ttl_sec" =>
          ctx := ({ ctx with cache_ttl_seconds := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) value'3).toOption.getD (0 : Int) } : (Gen.network.GridContext α))
        | "only_best_default" =>
          if (¬ (skip.only_best = true)) then
            ctx := ({ ctx with only_best_default := some ((Gen.network.truthy (α := α)) value'3) } : (Gen.network.GridContext α))
          else
            match t'4 with
            | _ =>
              pure ()
        | _ =>
          match t'4 with
          | _ =>
            pure ()
  return ctx

@[nospecialize] def Gen.network.GridContext.added_search_paths {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Array String) :=
  self.search_paths

@[nospecialize] def Gen.network.GridContext.finder {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Option Gen.network.FileFinder) :=
  self.file_finder

@[nospecialize] def Gen.network.GridContext.cache_directory {α : Type} [Num α] (self : (Gen.network.GridContext α)) : String :=
  (Gen.network.GridContext.writable_directory (α := α) self).getD default

@[nospecialize] def Gen.network.GridContext.has_explicit_user_directory {α : Type} [Num α] (self : (Gen.network.GridContext α)) : Bool :=
  self.cache_dir.isSome

@[nospecialize] def Gen.network.GridContext.is_hermetic {α : Type} [Num α] (self : (Gen.network.GridContext α)) : Bool :=
  self.hermetic

@[nospecialize] def Gen.network.GridContext.file_api' {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Option (Gen.file_api.FileApi α)) :=
  Option.map (fun (handle : (Gen.network.FileApiHandle α)) => handle.f0) self.file_api

@[nospecialize] def Gen.network.ACTIVE {α : Type} [Num α] : (Option (Gen.network.GridContext α)) :=
  none

@[nospecialize] def Gen.network.suspended {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) : (Gen.network.GridContext α) := Id.run do
  let mut ctx := ctx
  if (Gen.grid_info.network_suspended (α := α)) = true then
    ctx := ({ ctx with enabled := false } : (Gen.network.GridContext α))
  return ctx

@[nospecialize] def Gen.network.is_file_with {α : Type} [Num α] (api : (Option (Gen.file_api.FileApi α))) (path : String) : Bool :=
  (Option.map (fun (api'1 : (Gen.file_api.FileApi α)) => api'1.exists' path) api).getD ((fun (_ : Unit) => Gen.outside.is_file (α := α) path) ())

@[nospecialize] def Gen.network.with_context {α : Type} [Num α] {T' : Type} [Inhabited T'] (ctx : (Gen.network.GridContext α)) (body : (Unit → T')) : T' :=
  body ()

@[nospecialize] def Gen.network.remote_url_in {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (name : String) : (Option String) := Id.run do
  if ((Gen.network.is_explicit_path (α := α)) name) = true then
    return none
  if ((Gen.network.is_http (α := α)) name) = true then
    return some name
  let file_name := ((Gen.network.proj_grid_filename (α := α)) name).getD name
  match (Gen.network.direct_url (α := α)) file_name with
  | some url =>
    match Rs.stripPrefix url (Rs.pStr "https://cdn.proj.org/") with
    | some rest =>
      return (Gen.network.join_endpoint (α := α)) ctx.endpoint rest
    | _ =>
      pure ()
    if ((Gen.network.is_http (α := α)) url) = true then
      return some url
  | _ =>
    pure ()
  return (Gen.network.join_endpoint (α := α)) ctx.endpoint file_name

@[nospecialize] def Gen.network.GridContext.reading_callbacks {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Option (Gen.network.Callbacks α)) :=
  self.callbacks.or (if self.enabled then some (self.builtin.getD ((fun (_ : Unit) => Gen.network.builtin_callbacks (α := α)) ())) else none)

@[nospecialize] def Gen.network.GridContext.grid_info' {α : Type} [Num α] (self : (Gen.network.GridContext α)) : Gen.grid_info.GridInfoCache :=
  self.grid_info

@[nospecialize] def Gen.network.GridContext.network_possible {α : Type} [Num α] (self : (Gen.network.GridContext α)) : Bool :=
  false || self.callbacks.isSome

@[nospecialize] def Gen.network.GridContext.push_search_path {α : Type} [Num α] (self : (Gen.network.GridContext α)) (path : String) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with search_paths := self.search_paths.push path } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.FileApiHandle.fmt {α : Type} [Num α] (self : (Gen.network.FileApiHandle α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "FileApi"
  .ok ()
  return f

@[nospecialize] def Gen.network.GridContext.ca_bundle' {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Option String) :=
  self.ca_bundle

@[nospecialize] def Gen.network.GridContext.cache_settings {α : Type} [Num α] (self : (Gen.network.GridContext α)) : Gen.network_cache.Settings :=
  (let path := self.cache_path.getD (Rs.pathJoin (Gen.network.GridContext.cache_directory (α := α) self) (Gen.network_cache.DEFAULT_FILE_NAME (α := α) : String)); ({ path := path, max_bytes := self.cache_max_bytes, ttl_seconds := self.cache_ttl_seconds } : Gen.network_cache.Settings))

@[nospecialize] def Gen.network.GridContext.clear_cache_dir {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with cache_dir := none } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.GridContext.clear_file_finder {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with file_finder := none } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.GridContext.replace_search_paths {α : Type} [Num α] (self : (Gen.network.GridContext α)) (paths : (Array String)) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with search_paths := paths } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.GridContext.reset_grid_info {α : Type} [Num α] (self : (Gen.network.GridContext α)) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with grid_info := (default : Gen.grid_info.GridInfoCache) } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.GridContext.set_ca_bundle {α : Type} [Num α] (self : (Gen.network.GridContext α)) (path : String) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with ca_bundle := some path } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.GridContext.set_cache_dir {α : Type} [Num α] (self : (Gen.network.GridContext α)) (path : String) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with cache_dir := some path } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.GridContext.set_callbacks {α : Type} [Num α] (self : (Gen.network.GridContext α)) (callbacks : (Gen.network.Callbacks α)) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with callbacks := some callbacks } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.GridContext.set_file_api {α : Type} [Num α] (self : (Gen.network.GridContext α)) (api : (Gen.file_api.FileApi α)) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with file_api := some (Gen.network.FileApiHandle.mk api) } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.GridContext.set_file_finder {α : Type} [Num α] (self : (Gen.network.GridContext α)) (finder : Gen.network.FileFinder) : (Gen.network.GridContext α) := Id.run do
  let mut self := self
  self := ({ self with file_finder := some finder } : (Gen.network.GridContext α))
  return self

@[nospecialize] def Gen.network.build_url {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (name : String) : String := Id.run do
  if (((Gen.network.is_http (α := α)) name) = true) ∨ (((Gen.network.is_explicit_path (α := α)) name) = true) then
    return name
  return ((Gen.network.join_endpoint (α := α)) ctx.endpoint name).getD default

@[nospecialize] def Gen.network.make_directories.once {α : Type} [Num α] (rec' : ∀ (api : (Gen.file_api.FileApi α)) (path : String), (Except Gen.outside.IoError Unit)) (api : (Gen.file_api.FileApi α)) (path : String) : (Except Gen.outside.IoError Unit) := do
  if (api.exists' path) = true then
    return ()
  match Rs.parent path with
  | some parent =>
    if ¬ (parent.isEmpty = true) then
      let t'2 ← (rec') api parent
  | _ =>
    pure ()
  api.mkdir path

@[nospecialize] def Gen.network.make_directories.deep {α : Type} [Num α] (n : Nat) : ∀ (api : (Gen.file_api.FileApi α)) (path : String), (Except Gen.outside.IoError Unit) :=
  match n with
  | 0 => fun api path => default
  | n + 1 => fun api path => Gen.network.make_directories.once (α := α) (Gen.network.make_directories.deep (α := α) n) api path

@[nospecialize] def Gen.network.make_directories {α : Type} [Num α] (api : (Gen.file_api.FileApi α)) (path : String) : (Except Gen.outside.IoError Unit) :=
  Gen.network.make_directories.once (α := α) (Gen.network.make_directories.deep (α := α) Rs.loopFuel) api path

@[nospecialize] def Gen.network.create_directory_all {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (path : String) : (Except Gen.outside.IoError Unit) :=
  match Gen.network.GridContext.file_api' (α := α) ctx with | some api => (Gen.network.make_directories (α := α)) api path | none => (Gen.outside.create_dir_all (α := α)) path

@[nospecialize] def Gen.network.create_for_write {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (path : String) : (Except Gen.outside.IoError Gen.outside.Sink) := do
  match Gen.network.GridContext.file_api' (α := α) ctx with
  | some api =>
    let t'2 ← api.open' path Gen.file_api.FileAccess.Create
    let file := t'2
    return Gen.outside.File.into_sink (α := α) file
  | none =>
    (Gen.outside.File.create (α := α)) path

@[nospecialize] def Gen.network.direct_url_written {α : Type} [Num α] (name : String) : (Option String) := do
  let t'7 ← ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (do
          let t'4 ← Gen.outside.Connection.prepare_cached (α := α) connection "SELECT url, direct_download FROM grid_alternatives WHERE proj_grid_name = ?1 OR old_proj_grid_name = ?1 LIMIT 1"
          (Gen.outside.Statement.query_row (α := α) t'4 #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => (do
                  let t'5 ← Gen.outside.Row.get_text_opt (α := α) row (0 : Int)
                  let t'6 ← Gen.outside.Row.get_int_opt (α := α) row (1 : Int)
                  return (t'5, t'6))) : (Except Gen.outside.SqlError ((Option String) × (Option Int)))))) : (Except Gen.projdb.DbFail ((Option String) × (Option Int)))).toOption
  let (url, direct) := t'7
  if direct = (some (1 : Int)) then
    url.filter (fun (value : String) => !value.isEmpty)
  else
    none

@[nospecialize] def Gen.network.old_grid_filename_written {α : Type} [Num α] (name : String) : (Option String) := Id.run do
  if (¬ (((Gen.network.plain_name (α := α)) name) = true)) ∨ (¬ ((Rs.contains name (Rs.pStr ".tif")) = true)) then
    return none
  let old := ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (do
          let t'1 ← Gen.outside.Connection.prepare_cached (α := α) connection "SELECT old_proj_grid_name FROM grid_alternatives WHERE proj_grid_name = ?1"
          (Gen.outside.Statement.query_row (α := α) t'1 #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text_opt (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Option String))))) : (Except Gen.projdb.DbFail (Option String))).toOption.join
  return old.filter (fun (old'2 : String) => !old'2.isEmpty)

@[nospecialize] def Gen.network.proj_grid_filename_written {α : Type} [Num α] (name : String) : (Option String) := Id.run do
  if ¬ (((Gen.network.bare_short_name (α := α)) name) = true) then
    return none
  return ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (do
          let t'1 ← Gen.outside.Connection.prepare_cached (α := α) connection "SELECT proj_grid_name FROM grid_alternatives WHERE old_proj_grid_name = ?1 AND proj_grid_name <> ''"
          (Gen.outside.Statement.query_row (α := α) t'1 #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError String)))) : (Except Gen.projdb.DbFail String)).toOption

@[nospecialize] def Gen.network.remove_file {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (path : String) : (Except Gen.outside.IoError Unit) :=
  match Gen.network.GridContext.file_api' (α := α) ctx with | some api => api.unlink path | none => (Gen.outside.remove_file (α := α)) path

@[nospecialize] def Gen.network.rename_file {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (from' : String) (to : String) : (Except Gen.outside.IoError Unit) :=
  match Gen.network.GridContext.file_api' (α := α) ctx with | some api => api.rename from' to | none => (Gen.outside.rename (α := α)) from' to

@[nospecialize] def Gen.network.with_context_written {α : Type} [Num α] {T' : Type} [Inhabited T'] (ctx : (Gen.network.GridContext α)) (body : ((Option (Gen.network.GridContext α)) → T')) : (T' × (Option (Gen.network.GridContext α))) :=
  (let previous := (fun (slot : (Option (Gen.network.GridContext α))) => slot) (Gen.network.ACTIVE (α := α) : (Option (Gen.network.GridContext α))); let answer := body (some ctx); (answer, previous))

end ProjModel
