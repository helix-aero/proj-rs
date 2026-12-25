-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.network_chunks.s00
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.network_chunks.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network.find_file {α : Type} [Num α] (name : String) : (Option String) :=
  (Gen.gridpath.resolve (α := α)) name

@[nospecialize] def Gen.network.decide_download {α : Type} [Num α] (name : String) : (Option Gen.network.Download) := do
  let ctx := Gen.network.context (α := α)
  if (¬ (ctx.enabled = true)) ∨ (((Gen.gridpath.resolve (α := α)) name).isSome = true) then
    return (← none)
  let t'1 ← (Gen.network.remote_url_in (α := α)) ctx name
  let url := t'1
  let t'2 ← (Gen.network.cache_file_name_for (α := α)) url name
  some ({ url := url } : Gen.network.Download)

@[nospecialize] def Gen.network.open_remote_grid_with {α : Type} [Num α] (name : String) (look_up : (String → Unit)) : (Option String) := do
  let t'1 ← (Gen.network.decide_download (α := α)) name
  let download := t'1
  let t'2 ← Gen.network.GridContext.reading_callbacks (α := α) (Gen.network.context (α := α))
  let callbacks := t'2
  let mut file := (Gen.network_chunks.RemoteFile.new (α := α)) download.url callbacks
  let mut t'3 : Bool := default
  let t'6 := Gen.network_chunks.RemoteFile.read_at (α := α) file (0 : Int) (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)
  match t'6 with
  | .ok (t'4, t'5) =>
    file := t'5
  | .error _ => pure ()
  match Except.map (fun x => x.1) t'6 with
  | .ok _ =>
    t'3 := true
  | .error error =>
    t'3 := false
  let opened := t'3
  let t'8 := Gen.network_chunks.RemoteFile.release (α := α) file
  file := t'8
  if opened then some download.url else none

@[nospecialize] def Gen.network.fetch_with_callbacks {α : Type} [Num α] (callbacks : (Gen.network.Callbacks α)) (url : String) : (Option (Array Int)) := Id.run do
  let mut file := (Gen.network_chunks.RemoteFile.new (α := α)) url callbacks
  let t'3 := Gen.network_chunks.RemoteFile.read_at (α := α) file (0 : Int) (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)
  match t'3 with
  | .ok (t'1, t'2) =>
    file := t'2
  | .error _ => pure ()
  match Except.map (fun x => x.1) t'3 with
  | .error error =>
    let t'5 := Gen.network_chunks.RemoteFile.release (α := α) file
    file := t'5
    return none
  | _ =>
    pure ()
  let (t'6, t'7) := Gen.network_chunks.RemoteFile.read_whole (α := α) file (Gen.network.MAX_GRID_BYTES (α := α) : Int)
  file := t'7
  let bytes := t'6
  let t'9 := Gen.network_chunks.RemoteFile.release (α := α) file
  file := t'9
  return bytes

end ProjModel
