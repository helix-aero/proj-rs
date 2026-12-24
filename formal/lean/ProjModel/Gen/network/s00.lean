-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.file_api
import ProjModel.Gen.log_channel
import ProjModel.Gen.network_cache
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.network.NetworkError where
  | Open (f0 : String)
  | ReadRange (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.network.NetworkHandle where
  f0 : Int
deriving Inhabited, Repr, DecidableEq

structure Gen.network.OpenReply where
  handle : Gen.network.NetworkHandle
  data : (Array Int)
deriving Inhabited, Repr, DecidableEq

structure Gen.network.NetworkCallbacks (α : Type) where
  open' : (String → Int → Int → (Except Gen.network.NetworkError Gen.network.OpenReply))
  header : (Gen.network.NetworkHandle → String → (Option String))
  read_range : (Gen.network.NetworkHandle → Int → Int → (Except Gen.network.NetworkError (Array Int)))
  close : (Gen.network.NetworkHandle → Unit)
deriving Inhabited

structure Gen.network.FileApiHandle (α : Type) where
  f0 : (Gen.file_api.FileApi α)
deriving Inhabited

structure Gen.network.FileFinder where
  f0 : (String → (Option String))
deriving Inhabited

def Gen.network.CDN_ENDPOINT {α : Type} [Num α] : String :=
  "https://cdn.proj.org"

def Gen.network.DEFAULT_CACHE_MAX_BYTES {α : Type} [Num α] : Int :=
  ((300 : Int) * (1024 : Int)) * (1024 : Int)

def Gen.network.DEFAULT_CACHE_TTL_SECONDS {α : Type} [Num α] : Int :=
  (Gen.network_cache.DEFAULT_TTL_SECONDS (α := α) : Int)

structure Gen.network.IniSkip where
  network : Bool
  endpoint : Bool
  only_best : Bool
deriving Inhabited, Repr, DecidableEq

def Gen.network.truthy {α : Type} [Num α] (value : String) : Bool :=
  ((Rs.eqIgnoreCase value "on") || (Rs.eqIgnoreCase value "yes")) || (Rs.eqIgnoreCase value "true")

def Gen.network.nonempty_env {α : Type} [Num α] (key : String) : (Option String) :=
  ((Gen.outside.var (α := α)) key).toOption.filter (fun (value : String) => !value.isEmpty)

def Gen.network.only_best_from_env {α : Type} [Num α] (value : (Option String)) : (Option Bool) :=
  Option.map (fun (value'2 : String) => (Gen.network.truthy (α := α)) value'2) (value.filter (fun (value'1 : String) => !value'1.isEmpty))

def Gen.network.is_file_with {α : Type} [Num α] (api : (Option (Gen.file_api.FileApi α))) (path : String) : Bool :=
  (Option.map (fun (api'1 : (Gen.file_api.FileApi α)) => api'1.exists' path) api).getD ((fun (_ : Unit) => Gen.outside.is_file (α := α) path) ())

def Gen.network.is_http {α : Type} [Num α] (name : String) : Bool :=
  (Rs.startsWith name (Rs.pStr "http://")) || (Rs.startsWith name (Rs.pStr "https://"))

def Gen.network.is_explicit_path {α : Type} [Num α] (name : String) : Bool := Id.run do
  let bytes := Rs.bytes name
  if ((Option.map (fun (byte : Int) => (decide (byte = (47 : Int))) || (decide (byte = (92 : Int)))) (Rs.getO bytes 0)).getD false) = true then
    return true
  if ((((((Rs.startsWith name (Rs.pStr "./")) = true) ∨ ((Rs.startsWith name (Rs.pStr ".\\")) = true)) ∨ ((Rs.startsWith name (Rs.pStr "../")) = true)) ∨ ((Rs.startsWith name (Rs.pStr "..\\")) = true)) ∨ ((Rs.startsWith name (Rs.pStr "~/")) = true)) ∨ ((Rs.startsWith name (Rs.pStr "~\\")) = true) then
    return true
  return (((decide ((Int.ofNat bytes.size) ≥ (3 : Int))) && (Rs.isAlpha (Rs.idx bytes (0 : Int)))) && (decide ((Rs.idx bytes (1 : Int)) = (58 : Int)))) && ((decide ((Rs.idx bytes (2 : Int)) = (92 : Int))) || (decide ((Rs.idx bytes (2 : Int)) = (47 : Int))))

def Gen.network.plain_name {α : Type} [Num α] (name : String) : Bool :=
  ((((!name.isEmpty) && (!(Rs.contains name (Rs.pChar '/')))) && (!(Rs.contains name (Rs.pChar '\\')))) && (!((Gen.network.is_http (α := α)) name))) && (!((Gen.network.is_explicit_path (α := α)) name))

def Gen.network.old_grid_filename {α : Type} [Num α] (name : String) : (Option String) := do
  if (¬ (((Gen.network.plain_name (α := α)) name) = true)) ∨ (¬ ((Rs.contains name (Rs.pStr ".tif")) = true)) then
    return (← none)
  let connection := Gen.outside.embedded (α := α)
  let t'1 ← (Gen.outside.Connection.prepare_cached (α := α) connection "SELECT old_proj_grid_name FROM grid_alternatives WHERE proj_grid_name = ?1").toOption
  let statement := t'1
  let t'2 ← (Gen.outside.Statement.query_row (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text_opt (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Option String))).toOption
  let old := t'2
  old.filter (fun (old'3 : String) => !old'3.isEmpty)

def Gen.network.bare_short_name {α : Type} [Num α] (name : String) : Bool :=
  ((Gen.network.plain_name (α := α)) name) && (!(Rs.contains name (Rs.pStr ".tif")))

def Gen.network.proj_grid_filename {α : Type} [Num α] (name : String) : (Option String) := do
  if ¬ (((Gen.network.bare_short_name (α := α)) name) = true) then
    return (← none)
  let connection := Gen.outside.embedded (α := α)
  let t'1 ← (Gen.outside.Connection.prepare_cached (α := α) connection "SELECT proj_grid_name FROM grid_alternatives WHERE old_proj_grid_name = ?1 AND proj_grid_name <> ''").toOption
  let statement := t'1
  (Gen.outside.Statement.query_row (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError String)).toOption

def Gen.network.DEFER_AT_CREATION {α : Type} [Num α] : Bool :=
  false

def Gen.network.grids_defer_at_creation {α : Type} [Num α] : Bool :=
  (Gen.network.DEFER_AT_CREATION (α := α) : Bool)

def Gen.network.DEFER_GRIDS {α : Type} [Num α] : Bool :=
  false

def Gen.network.grids_may_be_deferred {α : Type} [Num α] : Bool :=
  (Gen.network.DEFER_GRIDS (α := α) : Bool)

def Gen.network.LAST_NOT_FOUND {α : Type} [Num α] : Bool :=
  false

def Gen.network.last_fetch_not_found {α : Type} [Num α] : Bool :=
  (Gen.network.LAST_NOT_FOUND (α := α) : Bool)

def Gen.network.INVERSE_PROBE {α : Type} [Num α] : Bool :=
  false

def Gen.network.inverse_probe_only {α : Type} [Num α] : Bool :=
  (Gen.network.INVERSE_PROBE (α := α) : Bool)

structure Gen.network.Download where
  url : String
deriving Inhabited, Repr, DecidableEq

def Gen.network.cache_file_name {α : Type} [Num α] (name : String) : (Option String) := do
  if ((name.isEmpty = true) ∨ ((Rs.contains name (Rs.pChar '\x00')) = true)) ∨ (((Rs.split name (Rs.pAny #['/', '\\'])).any (fun (part : String) => decide (part = ".."))) = true) then
    return (← none)
  let t'1 ← Rs.getO (Rs.split name (Rs.pAny #['/', '\\', '?'])).reverse 0
  let file := t'1
  if ((file.isEmpty = true) ∨ (file = ".")) ∨ (file = "..") then
    none
  else
    some file

def Gen.network.cache_file_name_for {α : Type} [Num α] (url : String) (name : String) : (Option String) :=
  if ((Gen.network.is_http (α := α)) name) = true then ((Gen.network.cache_file_name (α := α)) url) else (let file := ((Gen.network.proj_grid_filename (α := α)) name).getD name; (Gen.network.cache_file_name (α := α)) file)

def Gen.network.direct_url {α : Type} [Num α] (name : String) : (Option String) := do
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

def Gen.network.join_endpoint {α : Type} [Num α] (endpoint : String) (file : String) : (Option String) := Id.run do
  if ((endpoint.isEmpty = true) ∨ (file.isEmpty = true)) ∨ ((Rs.contains file (Rs.pChar '\x00')) = true) then
    return none
  if (Rs.endsWith endpoint (Rs.pChar '/')) = true then
    return some (endpoint ++ file)
  else
    return some (endpoint ++ "/" ++ file)

def Gen.network.content_range_total {α : Type} [Num α] (value : String) : (Option Int) := do
  let t'1 ← Rs.rsplitOnce value (Rs.pChar '/')
  (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim t'1.2)).toOption

def Gen.network.MAX_GRID_BYTES {α : Type} [Num α] : Int :=
  ((512 : Int) * (1024 : Int)) * (1024 : Int)

def Gen.network.not_opened {α : Type} [Num α] (url : String) (error : Gen.network.NetworkError) : Unit := Id.run do
  let message := match error with | Gen.network.NetworkError.Open message | Gen.network.NetworkError.ReadRange message => message
  return ()

structure Gen.network.NoNetwork where
deriving Inhabited, Repr, DecidableEq

def Gen.network.NetworkCallbacks.header' {α : Type} [Num α] (self : (Gen.network.NetworkCallbacks α)) (handle : Gen.network.NetworkHandle) (name : String) : (Option String) :=
  (let u_unused := (handle, name); none)

def Gen.network.NoNetwork.close {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_handle : Gen.network.NetworkHandle) : Unit :=
  ()

def Gen.network.NO_NETWORK {α : Type} [Num α] : String :=
  "Network functionality not available"

def Gen.network.NoNetwork.open' {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_url : String) (u_offset : Int) (u_size : Int) : (Except Gen.network.NetworkError Gen.network.OpenReply) :=
  .error (Gen.network.NetworkError.Open (Gen.network.NO_NETWORK (α := α) : String))

def Gen.network.NoNetwork.read_range {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_h : Gen.network.NetworkHandle) (u_o : Int) (u_n : Int) : (Except Gen.network.NetworkError (Array Int)) :=
  .error (Gen.network.NetworkError.ReadRange (Gen.network.NO_NETWORK (α := α) : String))

def Gen.network.NoNetwork.toNetworkCallbacks {α : Type} [Num α] (self : Gen.network.NoNetwork) : (Gen.network.NetworkCallbacks α) :=
  let base : (Gen.network.NetworkCallbacks α) := { (default : (Gen.network.NetworkCallbacks α)) with open' := Gen.network.NoNetwork.open' (α := α) self, read_range := Gen.network.NoNetwork.read_range (α := α) self, close := Gen.network.NoNetwork.close (α := α) self }
  { base with header := Gen.network.NetworkCallbacks.header' (α := α) base }

def Gen.network.with_inverse_probe {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  body ()

def Gen.network.NetworkError.fmt {α : Type} [Num α] (self : Gen.network.NetworkError) (formatter : String) : (Except Unit String) := do
  let mut formatter := formatter
  match self with
  | Gen.network.NetworkError.Open message =>
    let t'2 := formatter
    formatter := formatter ++ ("cannot open the remote file: " ++ message)
    .ok ()
    return formatter
  | Gen.network.NetworkError.ReadRange message =>
    let t'4 := formatter
    formatter := formatter ++ ("cannot read the remote file: " ++ message)
    .ok ()
    return formatter

def Gen.network.with_deferred_grids {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  body ()

def Gen.network.with_grids_deferred_at_creation {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  body ()

def Gen.network.with_candidate_grids {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  ((Gen.network.with_deferred_grids (α := α)) (fun (_ : Unit) => ((Gen.network.with_grids_deferred_at_creation (α := α)) body : T')) : T')

def Gen.network.FileApiHandle.fmt {α : Type} [Num α] (self : (Gen.network.FileApiHandle α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "FileApi"
  .ok ()
  return f

def Gen.network.http_get_validated {α : Type} [Num α] (u_url : String) : (Option Gen.network_cache.Fetched) :=
  none

opaque Gen.network.make_directories {α : Type} [Num α] (a0 : (Gen.file_api.FileApi α)) (a1 : String) : (Except Gen.outside.IoError Unit)

end ProjModel
