-- Written by formal/extract from src/grid_file.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.file_api.s00
import ProjModel.Gen.file_api.s01
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.grid_file.LocalFile (α : Type) where
  path : String
  api : (Option (Gen.file_api.FileApi α))
  size : Int
  handle : (Option Gen.outside.File)
deriving Inhabited

@[nospecialize] def Gen.grid_file.LocalFile.read_at {α : Type} [Num α] (self : (Gen.grid_file.LocalFile α)) (offset : Int) (len : Int) : (Except Gen.outside.IoError ((Array Int) × (Gen.grid_file.LocalFile α))) := do
  let mut self := self
  let t'1 ← (Gen.outside.read (α := α)) self.path
  let bytes := t'1
  let from' := Rs.imin offset (Int.ofNat bytes.size)
  let to := Rs.imin (from' + len) (Int.ofNat bytes.size)
  return (Rs.slice bytes from' to, self)

@[nospecialize] def Gen.grid_file.LocalFile.open' {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError (Gen.grid_file.LocalFile α)) := do
  let t'1 ← (Gen.outside.read (α := α)) path
  let bytes := t'1
  return ({ path := path, api := none, size := Int.ofNat bytes.size, handle := none } : (Gen.grid_file.LocalFile α))

@[noinline, nospecialize] def Gen.grid_file.LocalFile.fmt.hit {α : Type} [Num α] (a0 : (Gen.grid_file.LocalFile α)) (a1 : String) : (Except Unit String) :=
  dbgTrace "opaque grid_file::LocalFile::fmt" fun _ => default
@[implemented_by Gen.grid_file.LocalFile.fmt.hit] opaque Gen.grid_file.LocalFile.fmt {α : Type} [Num α] (a0 : (Gen.grid_file.LocalFile α)) (a1 : String) : (Except Unit String)

@[nospecialize] def Gen.grid_file.LocalFile.handle' {α : Type} [Num α] (self : (Gen.grid_file.LocalFile α)) : (Except Gen.outside.IoError (Gen.outside.File × (Gen.grid_file.LocalFile α))) := do
  let mut self := self
  if self.handle.isNone = true then
    let mut t'1 : Gen.outside.File := default
    match self.api with
    | some api =>
      let t'3 ← api.open' self.path Gen.file_api.FileAccess.ReadOnly
      t'1 := t'3
    | none =>
      let t'5 ← (Gen.outside.File.open' (α := α)) self.path
      t'1 := t'5
    let opened := t'1
    self := ({ self with handle := some opened } : (Gen.grid_file.LocalFile α))
  let t'6 ← Rs.okOr self.handle ((Gen.outside.IoError.other (α := α)) "the grid file is not open")
  return (t'6, self)

end ProjModel
