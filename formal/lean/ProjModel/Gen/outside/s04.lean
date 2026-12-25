-- Written by formal/extract from formal/extract/model/outside.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.outside.whole_file {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) : (Except Unit (Array Int)) :=
  match file with | Gen.grid_file.GridFile.Local local' => Except.mapError (fun (_ : Gen.outside.IoError) => ()) ((Gen.outside.read (α := α)) local'.path) | _ => .error ()

end ProjModel
