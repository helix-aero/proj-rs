-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.network_chunks.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network_chunks.RemoteReader (α : Type) where
  file : (Gen.grid_file.GridFile α)
  position : Int
  window : (Option (Int × (Array Int)))
deriving Inhabited

@[nospecialize] def Gen.network_chunks.RemoteReader.file' {α : Type} [Num α] (self : (Gen.network_chunks.RemoteReader α)) : (Gen.grid_file.GridFile α) :=
  (.ok self.file : Except Unit _).toOption.getD default

@[nospecialize] def Gen.network_chunks.RemoteReader.new {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) : (Gen.network_chunks.RemoteReader α) :=
  ({ file := file, position := (0 : Int), window := none } : (Gen.network_chunks.RemoteReader α))

@[nospecialize] def Gen.network_chunks.RemoteReader.window_read {α : Type} [Num α] (self : (Gen.network_chunks.RemoteReader α)) (len : Int) : ((Option (Array Int)) × (Gen.network_chunks.RemoteReader α)) := Id.run do
  let mut self := self
  let some t'1 := self.window
    | return (none, self)
  let (start, bytes) := t'1
  let from' := ((Rs.checkedI 0 (2 ^ 64 - 1) (self.position - start)).bind (fun (offset : Int) => (if 0 ≤ offset ∧ offset ≤ (2 ^ 64 - 1) then Except.ok offset else Except.error ()).toOption)).getD ((2 ^ 64 - 1) : Int)
  let served : (Array Int) := (Option.map (fun (rest : (Array Int)) => Rs.slice rest (0 : Int) (Rs.imin (Int.ofNat rest.size) len)) (if from' ≤ (Int.ofNat bytes.size) ∧ (Int.ofNat bytes.size) ≤ Int.ofNat bytes.size then some (Rs.slice bytes from' (Int.ofNat bytes.size)) else none)).getD default
  return (some served, self)

@[nospecialize] def Gen.network_chunks.RemoteReader.read {α : Type} [Num α] (self : (Gen.network_chunks.RemoteReader α)) (buf : (Array Int)) : (Except Gen.outside.IoError (Int × (Gen.network_chunks.RemoteReader α) × (Array Int))) := do
  let mut self := self
  let mut buf := buf
  if buf.isEmpty = true then
    return ((0 : Int), self, buf)
  let (t'1, t'2) := Gen.network_chunks.RemoteReader.window_read (α := α) self (Int.ofNat buf.size)
  self := t'2
  match t'1 with
  | some served =>
    let count := Int.ofNat served.size
    buf := Rs.blit buf 0 served
    self := ({ self with position := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.position + ((Gen.network_chunks.len_u64 (α := α)) served))) } : (Gen.network_chunks.RemoteReader α))
    return (count, self, buf)
  | _ =>
    pure ()
  let (t'3, t'4) ← Gen.grid_file.GridFile.read_at (α := α) (Gen.network_chunks.RemoteReader.file' (α := α) self) self.position (Int.ofNat buf.size)
  let bytes := t'3
  let count := Rs.imin (Int.ofNat bytes.size) (Int.ofNat buf.size)
  buf := Rs.blit buf 0 (Rs.slice bytes (0 : Int) count)
  self := ({ self with position := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.position + ((Gen.network_chunks.len_u64 (α := α)) (Rs.slice bytes (0 : Int) count)))) } : (Gen.network_chunks.RemoteReader α))
  return (count, self, buf)

@[nospecialize] def Gen.network_chunks.RemoteReader.seek {α : Type} [Num α] (self : (Gen.network_chunks.RemoteReader α)) (position : Gen.outside.SeekFrom) : (Except Gen.outside.IoError (Int × (Gen.network_chunks.RemoteReader α))) := do
  let mut self := self
  let mut t'1 : (Option Int) := default
  match position with
  | Gen.outside.SeekFrom.Start offset =>
    t'1 := some offset
  | Gen.outside.SeekFrom.Current delta =>
    t'1 := if 0 ≤ self.position + delta ∧ self.position + delta ≤ (2 ^ 64 - 1) then some (self.position + delta) else none
  | Gen.outside.SeekFrom.End delta =>
    let t'5 ← Rs.okOr (Gen.grid_file.GridFile.size (α := α) (Gen.network_chunks.RemoteReader.file' (α := α) self)) ((Gen.outside.IoError.other (α := α)) "the size of the grid file is unknown")
    let size := t'5
    t'1 := if 0 ≤ size + delta ∧ size + delta ≤ (2 ^ 64 - 1) then some (size + delta) else none
  let next := t'1
  let t'6 ← Rs.okOr next ((Gen.outside.IoError.other (α := α)) "seek before the start of the file")
  let next'7 := t'6
  self := ({ self with position := next'7 } : (Gen.network_chunks.RemoteReader α))
  return (next'7, self)

@[nospecialize] def Gen.network_chunks.RemoteReader.set_window {α : Type} [Num α] (self : (Gen.network_chunks.RemoteReader α)) (start : Int) (bytes : (Array Int)) : (Gen.network_chunks.RemoteReader α) := Id.run do
  let mut self := self
  self := ({ self with window := some (start, bytes) } : (Gen.network_chunks.RemoteReader α))
  return self

end ProjModel
