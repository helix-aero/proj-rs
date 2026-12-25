-- Written by formal/extract from src/grid_file.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s02
import ProjModel.Gen.network.s00
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.grid_file.GridFile (α : Type) where
  | Remote (f0 : (Gen.network_chunks.RemoteFile α))
  | Local (f0 : (Gen.grid_file.LocalFile α))
deriving Inhabited

@[nospecialize] def Gen.grid_file.GridFile.read_at {α : Type} [Num α] (self : (Gen.grid_file.GridFile α)) (offset : Int) (len : Int) : (Except Gen.outside.IoError ((Array Int) × (Gen.grid_file.GridFile α))) := do
  let mut self := self
  match self with
  | Gen.grid_file.GridFile.Remote file =>
    let mut file := file
    let t'4 := Gen.network_chunks.RemoteFile.read_at (α := α) file offset len
    match t'4 with
    | .ok (t'2, t'3) =>
      file := t'3
      self := Gen.grid_file.GridFile.Remote file
    | .error _ => pure ()
    let t'5 ← Except.mapError (fun x => (Gen.outside.IoError.other (α := α)) ((Gen.network.NetworkError.fmt (α := α) x "").toOption.getD "")) (Except.map (fun x => x.1) t'4)
    return (t'5, self)
  | Gen.grid_file.GridFile.Local file =>
    let mut file := file
    let t'9 := Gen.grid_file.LocalFile.read_at (α := α) file offset len
    match t'9 with
    | .ok (t'7, t'8) =>
      file := t'8
      self := Gen.grid_file.GridFile.Local file
    | .error _ => pure ()
    let t'10 ← Except.map (fun x => x.1) t'9
    return (t'10, self)

@[nospecialize] def Gen.grid_file.GridFile.release {α : Type} [Num α] (self : (Gen.grid_file.GridFile α)) : (Gen.grid_file.GridFile α) := Id.run do
  let mut self := self
  match self with
  | Gen.grid_file.GridFile.Remote file =>
    let mut file := file
    let t'3 := Gen.network_chunks.RemoteFile.release (α := α) file
    file := t'3
    self := Gen.grid_file.GridFile.Remote file
  | Gen.grid_file.GridFile.Local file =>
    let mut file := file
    file := ({ file with handle := none } : (Gen.grid_file.LocalFile α))
    self := Gen.grid_file.GridFile.Local file
  return self

@[nospecialize] def Gen.grid_file.GridFile.read_whole {α : Type} [Num α] (self : (Gen.grid_file.GridFile α)) (max' : Int) : ((Option (Array Int)) × (Gen.grid_file.GridFile α)) := Id.run do
  let mut self := self
  match self with
  | Gen.grid_file.GridFile.Remote file =>
    let mut file := file
    let (t'2, t'3) := Gen.network_chunks.RemoteFile.read_whole (α := α) file max'
    file := t'3
    self := Gen.grid_file.GridFile.Remote file
    return (t'2, self)
  | Gen.grid_file.GridFile.Local file =>
    let mut file := file
    let some t'5 := (if 0 ≤ file.size ∧ file.size ≤ (2 ^ 64 - 1) then Except.ok file.size else Except.error ()).toOption.filter (fun (_ : Int) => decide (file.size ≤ max'))
      | return (none, self)
    let size := t'5
    let t'8 := Gen.grid_file.LocalFile.read_at (α := α) file (0 : Int) size
    match t'8 with
    | .ok (t'6, t'7) =>
      file := t'7
      self := Gen.grid_file.GridFile.Local file
    | .error _ => pure ()
    return ((Except.map (fun x => x.1) t'8).toOption.filter (fun (bytes : (Array Int)) => decide ((Int.ofNat bytes.size) = size)), self)

@[nospecialize] def Gen.grid_file.GridFile.chunk_read {α : Type} [Num α] (self : (Gen.grid_file.GridFile α)) : (Gen.grid_file.GridFile α) := Id.run do
  let mut self := self
  match self with
  | Gen.grid_file.GridFile.Local file =>
    let mut file := file
    file := ({ file with handle := none } : (Gen.grid_file.LocalFile α))
    self := Gen.grid_file.GridFile.Local file
  | _ =>
    pure ()
  return self

@[nospecialize] def Gen.grid_file.GridFile.has_changed {α : Type} [Num α] (self : (Gen.grid_file.GridFile α)) : Bool :=
  match self with | Gen.grid_file.GridFile.Remote file => Gen.network_chunks.RemoteFile.has_changed (α := α) file | Gen.grid_file.GridFile.Local _ => false

@[nospecialize] def Gen.grid_file.GridFile.size {α : Type} [Num α] (self : (Gen.grid_file.GridFile α)) : (Option Int) :=
  match self with | Gen.grid_file.GridFile.Remote file => Gen.network_chunks.RemoteFile.size (α := α) file | Gen.grid_file.GridFile.Local file => some file.size

end ProjModel
