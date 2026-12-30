-- Written by formal/extract from src/network_download.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_info.s01
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.network_cache.s01
import ProjModel.Gen.network_download.s00
import ProjModel.Gen.network_download.s01
import ProjModel.Gen.network_download.s02
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network_download.open_cache {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) : (Option (Gen.network_cache.DiskChunkCache α)) := do
  let t'1 ← Gen.network.GridContext.chunk_cache (α := α) ctx
  let path := t'1.path
  match (Rs.parent path).filter (fun (parent : String) => !parent.isEmpty) with
  | some parent =>
    let u_made := (Gen.network.create_directory_all (α := α)) ctx parent
  | _ =>
    pure ()
  (Gen.network_cache.DiskChunkCache.open' (α := α)) path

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

@[nospecialize] def Gen.network_download.write_download {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (url : String) (out : Gen.outside.Sink) (report : (α → Bool)) : (Except Gen.proj.ProjError (Gen.network_cache.FileProperties × Gen.outside.Sink)) := do
  let mut out := out
  let chunk := Gen.network_download.chunk_size (α := α)
  let t'1 ← Rs.okOr (Gen.network.GridContext.reading_callbacks (α := α) ctx) Gen.proj.ProjError.Network
  let callbacks := t'1
  let imp := Gen.network.Callbacks.imp' (α := α) callbacks
  let t'2 ← Except.mapError (fun (_ : Gen.network.NetworkError) => Gen.proj.ProjError.Network) (imp.open' url (0 : Int) ((Gen.network_download.usize_of (α := α)) chunk))
  let opened := t'2
  let handle := opened.handle
  let checked := Gen.network_cache.unix_now (α := α)
  let t'5 := Gen.network_download.fetch (α := α) imp opened out chunk checked report
  match t'5 with
  | .ok (t'3, t'4) =>
    out := t'4
  | .error _ => pure ()
  let written := Except.map (fun x => x.1) t'5
  let t'6 ← written
  return (t'6, out)

@[nospecialize] def Gen.network_download.download {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) (name : String) (ttl : Gen.proj.TtlSetting) (report : (α → Bool)) : (Except Gen.proj.ProjError Unit) := do
  let t'1 ← (Gen.network_download.is_download_needed (α := α)) ctx name ttl
  if ¬ (t'1 = true) then
    return ()
  let url := (Gen.network.build_url (α := α)) ctx name
  let t'2 ← Rs.okOr ((Gen.network.cache_file_name (α := α)) url) Gen.proj.ProjError.Network
  let file_name := t'2
  let t'3 ← Rs.okOr (Gen.network.GridContext.writable_directory (α := α) ctx) Gen.proj.ProjError.Path
  let directory := t'3
  let t'4 ← Except.mapError (fun (_ : Gen.outside.IoError) => Gen.proj.ProjError.Path) ((Gen.network.create_directory_all (α := α)) ctx directory)
  let local' := Rs.pathJoin directory file_name
  let count := (Gen.network_download.TEMPORARY_COUNT (α := α) : Int)
  let temporary := Rs.pathJoin directory (file_name ++ (toString Rs.World.process) ++ "_" ++ (toString count))
  let t'5 ← Except.mapError (fun (_ : Gen.outside.IoError) => Gen.proj.ProjError.Path) ((Gen.network.create_for_write (α := α)) ctx temporary)
  let mut out := t'5
  let t'8 := Gen.network_download.write_download (α := α) ctx url out report
  match t'8 with
  | .ok (t'6, t'7) =>
    out := t'7
  | .error _ => pure ()
  let written := Except.map (fun x => x.1) t'8
  let mut t'9 : Gen.network_cache.FileProperties := default
  match written with
  | .ok record =>
    t'9 := record
  | .error error =>
    let u_gone := (Gen.network.remove_file (α := α)) ctx temporary
    throw error
  let record := t'9
  let cache := (Gen.network_download.open_cache (α := α)) ctx
  match cache with
  | some cache'12 =>
    let u_forgotten := Gen.network_cache.DiskChunkCache.forget_download (α := α) cache'12 url
  | _ =>
    pure ()
  if ((Gen.network_download.put_in_place (α := α)) ctx temporary local').toOption.isNone = true then
    let u_gone := (Gen.network.remove_file (α := α)) ctx temporary
    throw Gen.proj.ProjError.Path
  let t'15 ← Rs.okOr cache Gen.proj.ProjError.Network
  Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.proj.ProjError.Network) (Gen.network_cache.DiskChunkCache.set_download_properties (α := α) t'15 url record)

end ProjModel
