-- Written by formal/extract from src/projdb.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s00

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

@[nospecialize] def Gen.projdb.open_connection {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

@[nospecialize] def Gen.projdb.shared_read_only {α : Type} [Num α] : (Except Gen.projdb.DbFail (Option (Gen.outside.Connection α))) :=
  .ok none

@[nospecialize] def Gen.projdb.read_only_image {α : Type} [Num α] : (Except Gen.outside.SqlError (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

@[nospecialize] def Gen.projdb.attach_aux {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError Unit) := do
  let .ok paths := (Gen.outside.var (α := α)) "PROJ_AUX_DB"
    | return ()
  let mut aliases : (Array String) := #[]
  let separator := if false = true then ';' else ':'
  for (index, path) in ((Rs.split paths (Rs.pChar separator)).filter (fun (path : String) => !path.isEmpty)).mapIdx fun k x => ((k : Int), x) do
    let alias := "aux" ++ (toString index)
    let quoted := Rs.replace path (Rs.pChar '\'') "''"
    let t'1 ← Gen.outside.Connection.execute_batch (α := α) connection ("ATTACH DATABASE '" ++ quoted ++ "' AS " ++ alias)
    aliases := aliases.push alias
  let t'2 ← Gen.outside.Connection.prepare (α := α) connection "SELECT name FROM main.sqlite_master WHERE type = 'table' AND name NOT LIKE 'sqlite_%'"
  let t'3 ← (Gen.outside.Statement.query_map (α := α) t'2 #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError String))))
  let t'4 ← Rs.sequence t'3
  let tables := t'4
  let mut order := tables.filter (fun (table : String) => (decide (table ≠ "metadata")) && (decide (table ≠ "usage")))
  order := order ++ (tables.filter (fun (table : String) => decide (table = "usage")))
  for table in order do
    let t'5 ← Gen.outside.Connection.prepare (α := α) connection ("PRAGMA main.table_info(\"" ++ table ++ "\")")
    let t'6 ← (Gen.outside.Statement.query_map (α := α) t'5 #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (1 : Int)) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError String))))
    let t'7 ← Rs.sequence t'6
    let columns := t'7
    let list := Rs.join (columns.map (fun (column : String) => "\"" ++ column ++ "\"")) ", "
    for alias in aliases do
      let present := (Gen.outside.Connection.query_row (α := α) connection ("SELECT name FROM " ++ alias ++ ".sqlite_master WHERE type = 'table' AND name = ?1") #[(Gen.outside.ValueRef.Text (Rs.bytes table))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError String)).toOption
      if present.isSome = true then
        let t'8 ← Gen.outside.Connection.execute_batch (α := α) connection ("INSERT OR REPLACE INTO main.\"" ++ table ++ "\" (" ++ list ++ ") SELECT " ++ list ++ " FROM " ++ alias ++ ".\"" ++ table ++ "\"")
  return ()

@[nospecialize] def Gen.projdb.with_aux {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  let t'1 ← (Gen.projdb.attach_aux (α := α)) connection
  return connection

@[nospecialize] def Gen.projdb.open_file {α : Type} [Num α] (path : String) (vfs : (Option String)) : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  (let flags := Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY (α := α) : Int) (Gen.outside.OpenFlags.SQLITE_OPEN_FULL_MUTEX (α := α) : Int); let opened := match vfs with | some name => (Gen.outside.Connection.open_with_flags_and_vfs (α := α)) path flags name | none => (Gen.outside.Connection.open_with_flags (α := α)) path flags; Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.projdb.DbFail.Open ("Open of " ++ path ++ " failed")) opened)

@[nospecialize] def Gen.projdb.with_db {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : ((Gen.outside.Connection α) → (Except Gen.outside.SqlError T'))) : (Except Gen.projdb.DbFail T') :=
  Except.mapError Gen.projdb.DbFail.Sql (body (Gen.outside.embedded (α := α)))

@[nospecialize] def Gen.projdb.READER {α : Type} [Num α] : (Option (Gen.outside.Connection α)) :=
  none

structure Gen.projdb.Session (α : Type) where
  depth : Int
  primary : (Option (Gen.outside.Connection α))
  spares : (Array (Gen.outside.Connection α))
deriving Inhabited

@[nospecialize] def Gen.projdb.Session.new {α : Type} [Num α] : (Gen.projdb.Session α) :=
  ({ depth := (0 : Int), primary := none, spares := #[] } : (Gen.projdb.Session α))

@[nospecialize] def Gen.projdb.SESSION {α : Type} [Num α] : (Gen.projdb.Session α) :=
  Gen.projdb.Session.new (α := α)

@[nospecialize] def Gen.projdb.SessionGuard.drop_written {α : Type} [Num α] (self : Gen.projdb.SessionGuard) : ((Gen.projdb.Session α) × Gen.projdb.SessionGuard) := Id.run do
  let mut self := self
  let mut session := (fun (session : (Gen.projdb.Session α)) => session) (Gen.projdb.SESSION (α := α) : (Gen.projdb.Session α))
  session := ({ session with depth := Rs.wrapU 64 (session.depth - (1 : Int)) } : (Gen.projdb.Session α))
  if session.depth = (0 : Int) then
    session := ({ session with primary := none } : (Gen.projdb.Session α))
    session := ({ session with spares := #[] } : (Gen.projdb.Session α))
  return (session, self)

@[nospecialize] def Gen.projdb.give_back {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : Unit :=
  ()

@[nospecialize] def Gen.projdb.give_back_written {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Gen.projdb.Session α) := Id.run do
  let mut session := (fun (session : (Gen.projdb.Session α)) => session) (Gen.projdb.SESSION (α := α) : (Gen.projdb.Session α))
  if ((Gen.outside.var_os (α := α)) "PROJ_AUX_DB").isSome = true then
    return session
  if session.depth > (0 : Int) then
    session := ({ session with spares := session.spares.push connection } : (Gen.projdb.Session α))
  return session

@[nospecialize] def Gen.projdb.keep_statements_written {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : ((Gen.outside.Connection α) × Int) :=
  (connection, (Gen.projdb.STATEMENT_CACHE (α := α) : Int))

@[nospecialize] def Gen.projdb.open_embedded {α : Type} [Num α] : (Except String (Gen.outside.Connection α)) :=
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.outside.SqlError.to_string (α := α) error) (Except.map (fun x => x) ((Gen.projdb.read_only_image (α := α)).bind (Gen.projdb.with_aux (α := α))))

@[nospecialize] def Gen.projdb.open_lazy_or_copy {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) := do
  if ((Gen.outside.var_os (α := α)) "PROJ_AUX_DB").isSome = true then
    return (← Gen.projdb.open_connection (α := α))
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.projdb.DbFail.Open (Gen.outside.SqlError.to_string (α := α) error)) (Gen.projdb.read_only_image (α := α))

@[nospecialize] def Gen.projdb.read_only_connection_written {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.projdb.DbFail.Open (Gen.outside.SqlError.to_string (α := α) error)) (Gen.projdb.read_only_image (α := α))

@[nospecialize] def Gen.projdb.session_written {α : Type} [Num α] : (Gen.projdb.Session α) := Id.run do
  let mut session := (fun (session : (Gen.projdb.Session α)) => session) (Gen.projdb.SESSION (α := α) : (Gen.projdb.Session α))
  session := ({ session with depth := session.depth + (1 : Int) } : (Gen.projdb.Session α))
  if session.depth = (1 : Int) then
    match Gen.projdb.shared_read_only (α := α) with
    | .ok (some shared) =>
      session := ({ session with primary := some shared } : (Gen.projdb.Session α))
    | _ =>
      pure ()
  return session

@[nospecialize] def Gen.projdb.shared_read_only_written {α : Type} [Num α] : (Except Gen.projdb.DbFail ((Option (Gen.outside.Connection α)) × (Option (Gen.outside.Connection α)))) := do
  let reader := (fun (reader : (Option (Gen.outside.Connection α))) => reader) (Gen.projdb.READER (α := α) : (Option (Gen.outside.Connection α)))
  if ((Gen.outside.var_os (α := α)) "PROJ_AUX_DB").isSome = true then
    return (none, reader)
  match reader with
  | some open' =>
    return (some open', some open')
  | _ =>
    pure ()
  let t'3 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.projdb.DbFail.Open (Gen.outside.SqlError.to_string (α := α) error)) (Gen.projdb.read_only_image (α := α))
  let image := t'3
  let (open', u_kept) := (image, (Gen.projdb.STATEMENT_CACHE (α := α) : Int))
  return (some open', some open')

@[nospecialize] def Gen.projdb.slot {α : Type} [Num α] : (Except String (Gen.outside.Connection α)) := do
  let DB : (Option (Except String (Gen.outside.Connection α))) := none
  DB.getD ((fun (_ : Unit) => Gen.projdb.open_embedded (α := α)) ())

@[nospecialize] def Gen.projdb.take_spare {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) :=
  .ok (Gen.outside.embedded (α := α))

@[nospecialize] def Gen.projdb.take_spare_written {α : Type} [Num α] : (Except Gen.projdb.DbFail (Gen.outside.Connection α)) := do
  if ((Gen.outside.var_os (α := α)) "PROJ_AUX_DB").isNone = true then
    let spares := (fun (session : (Gen.projdb.Session α)) => session.spares) (Gen.projdb.SESSION (α := α) : (Gen.projdb.Session α))
    match spares.back? with
    | some spare =>
      return spare
    | _ =>
      pure ()
  Gen.projdb.open_lazy_or_copy (α := α)

@[nospecialize] def Gen.projdb.with_db_written {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : ((Gen.outside.Connection α) → (Except Gen.outside.SqlError T'))) : (Except Gen.projdb.DbFail T') := do
  if (Gen.projdb.HELD (α := α) : Bool) = true then
    let t'1 ← Gen.projdb.take_spare (α := α)
    let connection := t'1
    let result := Except.mapError Gen.projdb.DbFail.Sql (body connection)
    return (← result)
  let t'2 ← Gen.projdb.shared_read_only (α := α)
  let shared := t'2
  let mut t'3 : (Gen.outside.Connection α) := default
  match shared with
  | some open' =>
    t'3 := (.ok open' : Except Unit _).toOption.getD default
  | none =>
    match Gen.projdb.slot (α := α) with
    | .ok mutex =>
      t'3 := (.ok mutex : Except Unit _).toOption.getD default
    | .error message =>
      throw (Gen.projdb.DbFail.Open message)
  let guard := t'3
  let u_held := Gen.projdb.Held.set (α := α)
  Except.mapError Gen.projdb.DbFail.Sql (body guard)

end ProjModel
