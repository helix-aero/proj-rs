-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.network_chunks.s00
import ProjModel.Gen.network_chunks.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network_chunks.RemoteFile.new {α : Type} [Num α] (url : String) (callbacks : (Gen.network.Callbacks α)) : (Gen.network_chunks.RemoteFile α) := Id.run do
  let version : (Option Gen.network_chunks.Validators) := Rs.mapGet ((.ok callbacks.chunks : Except Unit _).toOption.getD default).properties url
  let ctx := Gen.network.context (α := α)
  let disk := Gen.network.GridContext.chunk_cache (α := α) ctx
  let mut file := ({ url := url, callbacks := callbacks, handle := none, total := Option.map (fun (known : Gen.network_chunks.Validators) => known.size) version, version := version, changed := false, disk := disk, short_replies := (0 : Int), blocks := (1 : Int), last_downloaded := none } : (Gen.network_chunks.RemoteFile α))
  if file.total.isNone = true then
    let t'2 := Gen.network_chunks.RemoteFile.properties_from_disk (α := α) file
    file := t'2
  return file

end ProjModel
