-- Written by formal/extract from src/grid_file.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.grid_file.LocalFile.open_written {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError (Gen.grid_file.LocalFile α)) := do
  let mut file := ({ path := path, api := Gen.network.file_api (α := α), size := (0 : Int), handle := none } : (Gen.grid_file.LocalFile α))
  let (t'1, t'2) ← Gen.grid_file.LocalFile.handle' (α := α) file
  file := t'2
  let mut handle := t'1
  let (t'3, t'4) ← Gen.outside.File.seek (α := α) handle (Gen.outside.SeekFrom.End (0 : Int))
  handle := t'4
  file := ({ file with size := t'3 } : (Gen.grid_file.LocalFile α))
  file := ({ file with handle := some handle } : (Gen.grid_file.LocalFile α))
  return file

end ProjModel
