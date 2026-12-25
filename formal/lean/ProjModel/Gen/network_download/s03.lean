-- Written by formal/extract from src/network_download.rs. Do not edit.
import ProjModel.World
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

@[noinline, nospecialize] def Gen.network_download.download.hit {α : Type} [Num α] (a0 : (Gen.network.GridContext α)) (a1 : String) (a2 : Gen.proj.TtlSetting) (a3 : (α → Bool)) : (Except Gen.proj.ProjError (α → Bool)) :=
  dbgTrace "opaque network_download::download" fun _ => default
@[implemented_by Gen.network_download.download.hit] opaque Gen.network_download.download {α : Type} [Num α] (a0 : (Gen.network.GridContext α)) (a1 : String) (a2 : Gen.proj.TtlSetting) (a3 : (α → Bool)) : (Except Gen.proj.ProjError (α → Bool))

@[noinline, nospecialize] def Gen.network_download.open_cache.hit {α : Type} [Num α] (a0 : (Gen.network.GridContext α)) : (Option (Gen.network_cache.DiskChunkCache α)) :=
  dbgTrace "opaque network_download::open_cache" fun _ => default
@[implemented_by Gen.network_download.open_cache.hit] opaque Gen.network_download.open_cache {α : Type} [Num α] (a0 : (Gen.network.GridContext α)) : (Option (Gen.network_cache.DiskChunkCache α))

@[nospecialize] def Gen.network_download.probe_properties {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (url : String) : (Option (Int × String × String)) := do
  let t'1 ← Gen.network.GridContext.reading_callbacks (α := α) ctx
  let callbacks := t'1
  let imp := Gen.network.Callbacks.imp' (α := α) callbacks
  let t'2 ← (imp.open' url (0 : Int) (1 : Int)).toOption
  let handle := t'2.handle
  let size := (imp.header handle "Content-Range").bind (fun (value : String) => (Gen.network.content_range_total (α := α)) value)
  let last_modified : String := (imp.header handle "Last-Modified").getD default
  let etag : String := (imp.header handle "ETag").getD default
  let t'3 ← size
  some (t'3, last_modified, etag)

@[nospecialize] def Gen.network_download.is_download_needed {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (name : String) (ttl : Gen.proj.TtlSetting) : (Except Gen.proj.ProjError Bool) := do
  if ¬ (ctx.enabled = true) then
    throw Gen.proj.ProjError.Network
  let url := (Gen.network.build_url (α := α)) ctx name
  let some file_name := (Gen.network.cache_file_name (α := α)) url
    | return false
  let some directory := Gen.network.GridContext.writable_directory (α := α) ctx
    | return true
  let local' := Rs.pathJoin directory file_name
  if ¬ (((Gen.network.is_file_with (α := α)) (Gen.network.GridContext.file_api' (α := α) ctx) local') = true) then
    return true
  let some cache := (Gen.network_download.open_cache (α := α)) ctx
    | return false
  let some record := Gen.network_cache.DiskChunkCache.download_properties (α := α) cache url
    | return true
  if (ttl = Gen.proj.TtlSetting.Ignore) ∨ (¬ (((Gen.network_cache.is_expired (α := α)) record ctx.cache_ttl_seconds) = true)) then
    return false
  let some probe := (Gen.network_download.probe_properties (α := α)) ctx url
    | return false
  let (size, last_modified, etag) := probe
  if ((size ≠ record.size) ∨ (last_modified ≠ record.last_modified)) ∨ (etag ≠ record.etag) then
    return true
  let u_checked := Gen.network_cache.DiskChunkCache.set_download_last_checked (α := α) cache url (Gen.network_cache.unix_now (α := α))
  return false

@[nospecialize] def Gen.network_download.put_in_place {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (temporary : String) (local' : String) : (Except Gen.outside.IoError Unit) := do
  if (Gen.network.GridContext.file_api' (α := α) ctx).isSome = true then
    let u_replaced := (Gen.network.remove_file (α := α)) ctx local'
  (Gen.network.rename_file (α := α)) ctx temporary local'

end ProjModel
