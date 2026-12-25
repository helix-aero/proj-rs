-- Written by formal/extract from src/projdb.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projdb.DbFail where
  | Open (f0 : String)
  | Sql (f0 : Gen.outside.SqlError)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projdb.DbFail.fmt {α : Type} [Num α] (self : Gen.projdb.DbFail) (formatter : String) : (Except Unit String) := do
  let mut formatter := formatter
  match self with
  | Gen.projdb.DbFail.Open message =>
    let t'2 := formatter
    formatter := formatter ++ message
    .ok ()
    return formatter
  | Gen.projdb.DbFail.Sql error =>
    let t'4 := formatter
    formatter := formatter ++ (Gen.outside.SqlError.to_string (α := α) error)
    .ok ()
    return formatter

@[nospecialize] def Gen.projdb.read_only_connection {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

@[nospecialize] def Gen.projdb.keep_statements {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : Unit :=
  ()

@[noinline, nospecialize] def Gen.projdb.open_embedded_with_vfs.hit {α : Type} [Num α] (a0 : String) : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  dbgTrace "opaque projdb::open_embedded_with_vfs" fun _ => default
@[implemented_by Gen.projdb.open_embedded_with_vfs.hit] opaque Gen.projdb.open_embedded_with_vfs {α : Type} [Num α] (a0 : String) : (Except Gen.projdb.DbFail (Gen.outside.Connection α))

@[noinline, nospecialize] def Gen.projdb.open_file.hit {α : Type} [Num α] (a0 : String) (a1 : (Option String)) : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  dbgTrace "opaque projdb::open_file" fun _ => default
@[implemented_by Gen.projdb.open_file.hit] opaque Gen.projdb.open_file {α : Type} [Num α] (a0 : String) (a1 : (Option String)) : (Except Gen.projdb.DbFail (Gen.outside.Connection α))

@[nospecialize] def Gen.projdb.open_connection {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

@[nospecialize] def Gen.projdb.shared_read_only {α : Type} [Num α] : (Except Gen.projdb.DbFail (Option (Gen.outside.Connection α))) :=
  .ok none

@[nospecialize] def Gen.projdb.with_db {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : ((Gen.outside.Connection α) → (Except Gen.outside.SqlError T'))) : (Except Gen.projdb.DbFail T') :=
  Except.mapError Gen.projdb.DbFail.Sql (body (Gen.outside.embedded (α := α)))

@[noinline, nospecialize] def Gen.projdb.trigger_statements.hit {α : Type} [Num α] : (Except Gen.outside.SqlError (Array String)) :=
  dbgTrace "opaque projdb::trigger_statements" fun _ => default
@[implemented_by Gen.projdb.trigger_statements.hit] opaque Gen.projdb.trigger_statements {α : Type} [Num α] : (Except Gen.outside.SqlError (Array String))

structure Gen.projdb.Session (α : Type) where
  depth : Int
  primary : (Option (Gen.outside.Connection α))
  spares : (Array (Gen.outside.Connection α))
deriving Inhabited

@[nospecialize] def Gen.projdb.Session.new {α : Type} [Num α] : (Gen.projdb.Session α) :=
  ({ depth := (0 : Int), primary := none, spares := #[] } : (Gen.projdb.Session α))

@[nospecialize] def Gen.projdb.SESSION {α : Type} [Num α] : (Gen.projdb.Session α) :=
  Gen.projdb.Session.new (α := α)

@[noinline, nospecialize] def Gen.projdb.attach_aux.hit {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque projdb::attach_aux" fun _ => default
@[implemented_by Gen.projdb.attach_aux.hit] opaque Gen.projdb.attach_aux {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.projdb.copy_into.hit {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) :=
  dbgTrace "opaque projdb::copy_into" fun _ => default
@[implemented_by Gen.projdb.copy_into.hit] opaque Gen.projdb.copy_into {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.outside.Connection α))

@[nospecialize] def Gen.projdb.give_back {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : Unit :=
  ()

@[noinline, nospecialize] def Gen.projdb.open_embedded.hit {α : Type} [Num α] : (Except String (Gen.outside.Connection α)) :=
  dbgTrace "opaque projdb::open_embedded" fun _ => default
@[implemented_by Gen.projdb.open_embedded.hit] opaque Gen.projdb.open_embedded {α : Type} [Num α] : (Except String (Gen.outside.Connection α))

@[nospecialize] def Gen.projdb.read_only_image {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

@[nospecialize] def Gen.projdb.open_lazy_or_copy {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) := do
  if ((Gen.outside.var_os (α := α)) "PROJ_AUX_DB").isSome = true then
    return (← Gen.projdb.open_connection (α := α))
  Except.mapError (fun (error : Gen.projdb.DbFail) => Gen.projdb.DbFail.Open ((Gen.projdb.DbFail.fmt (α := α) error "").toOption.getD "")) (Gen.projdb.read_only_image (α := α))

@[noinline, nospecialize] def Gen.projdb.open_memory.hit {α : Type} [Num α] : (Except Gen.outside.SqlError (Gen.outside.Connection α)) :=
  dbgTrace "opaque projdb::open_memory" fun _ => default
@[implemented_by Gen.projdb.open_memory.hit] opaque Gen.projdb.open_memory {α : Type} [Num α] : (Except Gen.outside.SqlError (Gen.outside.Connection α))

@[nospecialize] def Gen.projdb.slot {α : Type} [Num α] : (Except String (Gen.outside.Connection α)) := do
  let DB : (Option (Except String (Gen.outside.Connection α))) := none
  DB.getD ((fun (_ : Unit) => Gen.projdb.open_embedded (α := α)) ())

@[nospecialize] def Gen.projdb.take_spare {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

@[noinline, nospecialize] def Gen.projdb.triggers.hit {α : Type} [Num α] : (Except Gen.outside.SqlError String) :=
  dbgTrace "opaque projdb::triggers" fun _ => default
@[implemented_by Gen.projdb.triggers.hit] opaque Gen.projdb.triggers {α : Type} [Num α] : (Except Gen.outside.SqlError String)

@[nospecialize] def Gen.projdb.with_aux {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  let t'1 ← (Gen.projdb.attach_aux (α := α)) connection
  return connection

end ProjModel
