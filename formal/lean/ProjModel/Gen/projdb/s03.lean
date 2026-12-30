-- Written by formal/extract from src/projdb.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s00
import ProjModel.Gen.projdb.s02
import ProjModel.Gen.projdb_exe.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projdb.read_only_image_written {α : Type} [Num α] : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  match (Gen.projdb_exe.open' (α := α)) (Gen.projdb.PROJ_PAGES (α := α) : (Array Int)) with
  | some connection =>
    return connection
  | _ =>
    pure ()
  let t'1 ← Gen.outside.Connection.open_in_memory (α := α)
  let empty := t'1
  let t'2 ← (Gen.projdb.deserialize_embedded (α := α)) empty "main"
  let connection := t'2
  let t'3 ← Gen.outside.Connection.pragma_update (α := α) connection none "mmap_size" "1073741824"
  return connection

end ProjModel
