-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.datadir.s03
import ProjModel.Gen.file_api.s00
import ProjModel.Gen.file_api.s01
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network.read_proj_ini {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) : (Option String) := do
  let t'1 ← Gen.datadir.Lookup.find (α := α) ((Gen.datadir.Lookup.of (α := α)) ctx) "proj.ini" (fun (path : String) => Gen.outside.is_file (α := α) path)
  let path := t'1
  let t'2 ← ((Gen.outside.read_to_string (α := α)) path).toOption
  let text := t'2
  if (decide ((Rs.slen text) ≤ ((100 : Int) * (1024 : Int)))) then some text else none

@[nospecialize] def Gen.network.GridContext.load_with {α : Type} [Num α] (search_paths : (Array String)) (cache_dir : (Option String)) : (Gen.network.GridContext α) := Id.run do
  let mut ctx : (Gen.network.GridContext α) := (Gen.network.GridContext.defaults (α := α)) search_paths cache_dir
  let env_network := (Gen.network.nonempty_env (α := α)) "PROJ_NETWORK"
  let env_endpoint := (Gen.network.nonempty_env (α := α)) "PROJ_NETWORK_ENDPOINT"
  let env_only_best := (Gen.outside.var_os (α := α)) "PROJ_ONLY_BEST_DEFAULT"
  ctx := ({ ctx with only_best_default := (Gen.network.only_best_from_env (α := α)) env_only_best } : (Gen.network.GridContext α))
  match (Gen.network.read_proj_ini (α := α)) ctx with
  | some text =>
    let t'2 := Gen.network.apply_ini (α := α) text ctx ({ network := env_network.isSome, endpoint := env_endpoint.isSome, only_best := env_only_best.isSome } : Gen.network.IniSkip)
    ctx := t'2
  | _ =>
    pure ()
  match env_network with
  | some value =>
    ctx := ({ ctx with enabled := (Gen.network.truthy (α := α)) value } : (Gen.network.GridContext α))
  | _ =>
    pure ()
  match env_endpoint with
  | some value =>
    ctx := ({ ctx with endpoint := value } : (Gen.network.GridContext α))
  | _ =>
    pure ()
  if ctx.endpoint.isEmpty = true then
    ctx := ({ ctx with endpoint := (Gen.network.CDN_ENDPOINT (α := α) : String) } : (Gen.network.GridContext α))
  return ctx

@[nospecialize] def Gen.network.GridContext.load {α : Type} [Num α] : (Gen.network.GridContext α) :=
  (Gen.network.GridContext.load_with (α := α)) #[] none

@[nospecialize] def Gen.network.default_context {α : Type} [Num α] : (Gen.network.GridContext α) := Id.run do
  let DEFAULT : (Option (Gen.network.GridContext α)) := none
  return DEFAULT.getD ((fun (_ : Unit) => Gen.network.GridContext.load (α := α)) ())

@[nospecialize] def Gen.network.context {α : Type} [Num α] : (Gen.network.GridContext α) :=
  (Gen.network.suspended (α := α)) (((fun (slot : (Option (Gen.network.GridContext α))) => slot) (Gen.network.ACTIVE (α := α) : (Option (Gen.network.GridContext α)))).getD (Gen.network.default_context (α := α)))

@[nospecialize] def Gen.network.file_api {α : Type} [Num α] : (Option (Gen.file_api.FileApi α)) :=
  Gen.network.GridContext.file_api' (α := α) (Gen.network.context (α := α))

@[nospecialize] def Gen.network.read_file {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError (Array Int)) := do
  let some api := Gen.network.file_api (α := α)
    | return (← (Gen.outside.read (α := α)) path)
  let t'1 ← api.open' path Gen.file_api.FileAccess.ReadOnly
  let mut file := t'1
  let (t'2, t'3) ← Gen.outside.File.seek (α := α) file (Gen.outside.SeekFrom.End (0 : Int))
  file := t'3
  let u_size := t'2
  let (t'4, t'5) ← Gen.outside.File.seek (α := α) file (Gen.outside.SeekFrom.Start (0 : Int))
  file := t'5
  let mut bytes : (Array Int) := #[]
  let (t'6, t'7, t'8) ← Gen.outside.File.read_to_end (α := α) file bytes
  file := t'7
  bytes := t'8
  return bytes

@[nospecialize] def Gen.network.active_or_environment {α : Type} [Num α] : (Gen.network.GridContext α) :=
  (Gen.network.suspended (α := α)) (((fun (slot : (Option (Gen.network.GridContext α))) => slot) (Gen.network.ACTIVE (α := α) : (Option (Gen.network.GridContext α)))).getD (Gen.network.GridContext.load (α := α)))

@[nospecialize] def Gen.network.default_searchpath {α : Type} [Num α] : String :=
  Gen.datadir.Lookup.searchpath (α := α) ((Gen.datadir.Lookup.of (α := α)) (Gen.network.context (α := α)))

@[nospecialize] def Gen.network.GridContext.searchpath {α : Type} [Num α] (self : (Gen.network.GridContext α)) : String :=
  Gen.datadir.Lookup.searchpath (α := α) ((Gen.datadir.Lookup.of (α := α)) self)

end ProjModel
