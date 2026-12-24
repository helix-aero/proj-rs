-- Written by formal/extract from src/projdb.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projdb.DbFail where
  | Open (f0 : String)
  | Sql (f0 : Gen.outside.SqlError)
deriving Inhabited, Repr, DecidableEq

def Gen.projdb.DbFail.fmt {α : Type} [Num α] (self : Gen.projdb.DbFail) (formatter : String) : (Except Unit String) := do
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

def Gen.projdb.read_only_connection {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

def Gen.projdb.keep_statements {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : Unit :=
  ()

opaque Gen.projdb.open_embedded_with_vfs {α : Type} [Num α] (a0 : String) : (Except Gen.projdb.DbFail (Gen.outside.Connection α))

opaque Gen.projdb.open_file {α : Type} [Num α] (a0 : String) (a1 : (Option String)) : (Except Gen.projdb.DbFail (Gen.outside.Connection α))

def Gen.projdb.OBJECTS_OF_ALIAS {α : Type} [Num α] : String :=
  "SELECT table_name, auth_name, code FROM alias_name WHERE alt_name = ?1 COLLATE NOCASE AND alt_name = ?1"

def Gen.projdb.OFFICIAL_ALIAS {α : Type} [Num α] : String :=
  "SELECT auth_name, code FROM alias_name WHERE alt_name = ?1 COLLATE NOCASE AND alt_name = ?1 AND table_name = ?2 AND source IN ('EPSG', 'PROJ')"

def Gen.projdb.open_connection {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

def Gen.projdb.shared_read_only {α : Type} [Num α] : (Except Gen.projdb.DbFail (Option (Gen.outside.Connection α))) :=
  .ok (some (Gen.outside.embedded (α := α)))

def Gen.projdb.with_db {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : ((Gen.outside.Connection α) → (Except Gen.outside.SqlError T'))) : (Except Gen.projdb.DbFail T') :=
  Except.mapError Gen.projdb.DbFail.Sql (body (Gen.outside.embedded (α := α)))

opaque Gen.projdb.trigger_statements {α : Type} [Num α] : (Except Gen.outside.SqlError (Array String))

def Gen.projdb.HELD {α : Type} [Num α] : Bool :=
  false

structure Gen.projdb.Held where
deriving Inhabited, Repr, DecidableEq

def Gen.projdb.Held.drop {α : Type} [Num α] (self : Gen.projdb.Held) : Gen.projdb.Held := Id.run do
  let mut self := self
  return self

opaque Gen.projdb.Held.set {α : Type} [Num α] : Gen.projdb.Held

def Gen.projdb.MMAP_SIZE {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (30 : Int)

structure Gen.projdb.Session (α : Type) where
  depth : Int
  primary : (Option (Gen.outside.Connection α))
  spares : (Array (Gen.outside.Connection α))
deriving Inhabited

def Gen.projdb.Session.new {α : Type} [Num α] : (Gen.projdb.Session α) :=
  ({ depth := (0 : Int), primary := none, spares := #[] } : (Gen.projdb.Session α))

def Gen.projdb.SESSION {α : Type} [Num α] : (Gen.projdb.Session α) :=
  Gen.projdb.Session.new (α := α)

def Gen.projdb.STATEMENT_CACHE {α : Type} [Num α] : Int :=
  (64 : Int)

structure Gen.projdb.SessionGuard where
deriving Inhabited, Repr, DecidableEq

opaque Gen.projdb.SessionGuard.drop {α : Type} [Num α] (a0 : Gen.projdb.SessionGuard) : Gen.projdb.SessionGuard

opaque Gen.projdb.attach_aux {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError Unit)

opaque Gen.projdb.copy_into {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.outside.Connection α))

opaque Gen.projdb.give_back {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) : Unit

opaque Gen.projdb.open_embedded {α : Type} [Num α] : (Except String (Gen.outside.Connection α))

opaque Gen.projdb.read_only_image {α : Type} [Num α] : (Except Gen.outside.SqlError (Gen.outside.Connection α))

def Gen.projdb.open_lazy_or_copy {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) := do
  if ((Gen.outside.var_os (α := α)) "PROJ_AUX_DB").isSome = true then
    return (← Gen.projdb.open_connection (α := α))
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.projdb.DbFail.Open (Gen.outside.SqlError.to_string (α := α) error)) (Gen.projdb.read_only_image (α := α))

opaque Gen.projdb.open_memory {α : Type} [Num α] : (Except Gen.outside.SqlError (Gen.outside.Connection α))

opaque Gen.projdb.session {α : Type} [Num α] : Gen.projdb.SessionGuard

def Gen.projdb.slot {α : Type} [Num α] : (Except String (Gen.outside.Connection α)) := do
  let DB : (Option (Except String (Gen.outside.Connection α))) := none
  DB.getD ((fun (_ : Unit) => Gen.projdb.open_embedded (α := α)) ())

opaque Gen.projdb.take_spare {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α))

opaque Gen.projdb.triggers {α : Type} [Num α] : (Except Gen.outside.SqlError String)

def Gen.projdb.with_aux {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  let t'1 ← (Gen.projdb.attach_aux (α := α)) connection
  return connection

end ProjModel
