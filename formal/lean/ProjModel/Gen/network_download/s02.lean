-- Written by formal/extract from src/network_download.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s00
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.network_download.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network_download.write_piece {α : Type} [Num α] (out : Gen.outside.Sink) (bytes : (Array Int)) : (Except Gen.proj.ProjError (Int × Gen.outside.Sink)) := do
  let mut out := out
  let t'3 := Gen.outside.Sink.write_all (α := α) out bytes
  match t'3 with
  | .ok t'2 =>
    out := t'2
  | .error _ => pure ()
  let t'4 ← Except.mapError (fun (_ : Gen.outside.IoError) => Gen.proj.ProjError.Path) (Except.map (fun _ => ()) t'3)
  return ((if 0 ≤ (Int.ofNat bytes.size) ∧ (Int.ofNat bytes.size) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat bytes.size) else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int), out)

@[nospecialize] def Gen.network_download.copy_pieces {α : Type} [Num α] (out : Gen.outside.Sink) (total : Int) (first : (Array Int)) (chunk : Int) (report : (α → Bool)) (read : (Int → Int → (Option (Array Int)))) : (Except Gen.proj.ProjError Gen.outside.Sink) := do
  let mut out := out
  let mut read := read
  if (total = (0 : Int)) ∨ (first.isEmpty = true) then
    throw Gen.proj.ProjError.Network
  let (t'1, t'2) ← Gen.network_download.write_piece (α := α) out first
  out := t'2
  let mut written := t'1
  for _ in [0:Rs.loopFuel] do
    if ¬ (written < total) then break
    let wanted := Rs.imin chunk (total - written)
    let t'3 ← Rs.okOr ((read written wanted).filter (fun (part : (Array Int)) => decide ((if 0 ≤ (Int.ofNat part.size) ∧ (Int.ofNat part.size) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat part.size) else Except.error ()).toOption = (some wanted)))) Gen.proj.ProjError.Network
    let part := t'3
    let (t'4, t'5) ← Gen.network_download.write_piece (α := α) out part
    out := t'5
    written := written + t'4
    if ¬ ((report ((Gen.network_download.fraction (α := α)) written total)) = true) then
      throw Gen.proj.ProjError.Network
  return out

@[nospecialize] def Gen.network_download.fetch {α : Type} [Num α] (imp : (Gen.network.NetworkCallbacks α)) (opened : Gen.network.OpenReply) (out : Gen.outside.Sink) (chunk : Int) (checked : Int) (report : (α → Bool)) : (Except Gen.proj.ProjError (Gen.network_cache.FileProperties × Gen.outside.Sink)) := do
  let mut out := out
  let handle := opened.handle
  let t'1 ← Rs.okOr ((imp.header handle "Content-Range").bind (fun (value : String) => (Gen.network.content_range_total (α := α)) value)) Gen.proj.ProjError.Network
  let total := t'1
  let last_modified : String := (imp.header handle "Last-Modified").getD default
  let etag : String := (imp.header handle "ETag").getD default
  let same := fun (name : String) (first : String) => (Option.map (fun (now : String) => first.isEmpty || (decide (now = first))) (imp.header handle name)).getD true
  let read := fun (offset : Int) (len : Int) => (let t'2 := imp.read_range handle offset ((Gen.network_download.usize_of (α := α)) len); match t'2 with | .ok piece => (if (((same "Last-Modified" last_modified) = true) ∧ ((same "ETag" etag) = true)) then (some piece) else (match t'2 with | _ => none)) | _ => (match t'2 with | _ => none))
  let t'4 ← Gen.network_download.copy_pieces (α := α) out total opened.data chunk report read
  out := t'4
  return (({ size := total, last_checked := checked, last_modified := last_modified, etag := etag } : Gen.network_cache.FileProperties), out)

end ProjModel
