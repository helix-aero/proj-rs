-- Written by formal/extract from src/projdb.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s00
import ProjModel.Gen.projdb.s01
import ProjModel.Gen.projdb_pages.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projdb.deserialize_embedded {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (schema : String) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  let t'1 ← Rs.okOr (((Gen.projdb_pages.Pages.parse (α := α)) (Gen.projdb.PROJ_PAGES (α := α) : (Array Int))).bind (fun (pages : Gen.projdb_pages.Pages) => Gen.projdb_pages.Pages.whole (α := α) pages)) Gen.outside.SqlError.InvalidQuery
  let image := t'1
  return Gen.outside.Connection.with_image (α := α) connection schema image

@[nospecialize] def Gen.projdb.triggers {α : Type} [Num α] : (Except Gen.outside.SqlError String) :=
  Rs.okOr (((Gen.projdb_pages.Pages.parse (α := α)) (Gen.projdb.PROJ_PAGES (α := α) : (Array Int))).bind (fun (pages : Gen.projdb_pages.Pages) => Gen.projdb_pages.Pages.triggers' (α := α) pages)) Gen.outside.SqlError.InvalidQuery

@[nospecialize] def Gen.projdb.copy_into {α : Type} [Num α] (source : (Gen.outside.Connection α)) (target : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  let t'1 ← Gen.outside.Connection.backup (α := α) source target
  let target'2 := t'1
  let t'3 ← Gen.projdb.triggers (α := α)
  let statements := t'3
  let t'4 ← Gen.outside.Connection.execute_batch (α := α) target'2 statements
  return target'2

@[nospecialize] def Gen.projdb.open_embedded_with_vfs {α : Type} [Num α] (vfs : String) : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  (let open' := (fun (_ : Unit) => (do
          let t'1 ← (Gen.outside.Connection.open_with_flags_and_vfs (α := α)) ":memory:" (Gen.outside.OpenFlags.default' (α := α)) vfs
          let target := t'1
          let t'2 ← Gen.projdb.read_only_image (α := α)
          ((Gen.projdb.copy_into (α := α)) t'2 target).bind (Gen.projdb.with_aux (α := α)))); Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.projdb.DbFail.Open "Open of proj.db failed") (open' ()))

@[nospecialize] def Gen.projdb.trigger_statements {α : Type} [Num α] : (Except Gen.outside.SqlError (Array String)) := do
  let t'1 ← Gen.projdb.triggers (α := α)
  return (((Rs.splitInclusive t'1 (Rs.pStr "END;\n")).map (fun (x__ : String) => Rs.trim x__)).filter (fun (statement : String) => !statement.isEmpty)).map (fun (x__ : String) => x__)

@[nospecialize] def Gen.projdb.open_memory {α : Type} [Num α] : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  let t'1 ← Gen.projdb.read_only_image (α := α)
  let t'2 ← Gen.outside.Connection.open_in_memory (α := α)
  ((Gen.projdb.copy_into (α := α)) t'1 t'2).bind (Gen.projdb.with_aux (α := α))

@[nospecialize] def Gen.projdb.open_connection_written {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.projdb.DbFail.Open (Gen.outside.SqlError.to_string (α := α) error)) (Gen.projdb.open_memory (α := α))

end ProjModel
