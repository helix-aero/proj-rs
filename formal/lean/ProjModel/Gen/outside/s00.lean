-- Written by formal/extract from formal/extract/model/outside.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.outside.Instructions where
deriving Inhabited, Repr, DecidableEq

structure Gen.outside.Neon where
  neon : Gen.outside.Instructions
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.has_unit {α : Type} [Num α] (name : String) : Bool :=
  Rs.World.hasUnit name

@[nospecialize] def Gen.outside.Neon.try_new {α : Type} [Num α] : (Option Gen.outside.Neon) :=
  if ((Gen.outside.has_unit (α := α)) "neon") then some ({ neon := Gen.outside.Instructions.mk } : Gen.outside.Neon) else none

structure Gen.outside.V3 where
  avx : Gen.outside.Instructions
  avx2 : Gen.outside.Instructions
  fma : Gen.outside.Instructions
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.V3.try_new {α : Type} [Num α] : (Option Gen.outside.V3) :=
  if ((Gen.outside.has_unit (α := α)) "avx2") then some ({ avx := Gen.outside.Instructions.mk, avx2 := Gen.outside.Instructions.mk, fma := Gen.outside.Instructions.mk } : Gen.outside.V3) else none

structure Gen.outside.V4 where
  avx512f : Gen.outside.Instructions
  avx512dq : Gen.outside.Instructions
  sse2 : Gen.outside.Instructions
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.V4.try_new {α : Type} [Num α] : (Option Gen.outside.V4) :=
  if ((Gen.outside.has_unit (α := α)) "avx512") then some ({ avx512f := Gen.outside.Instructions.mk, avx512dq := Gen.outside.Instructions.mk, sse2 := Gen.outside.Instructions.mk } : Gen.outside.V4) else none

inductive Gen.outside.ValueRef (α : Type) where
  | Null
  | Integer (f0 : Int)
  | Real (f0 : α)
  | Text (f0 : (Array Int))
  | Blob (f0 : (Array Int))
deriving Inhabited

structure Gen.outside.Row (α : Type) where
  cells : (Array (Gen.outside.ValueRef α))
deriving Inhabited

inductive Gen.outside.ErrorCode where
  | DatabaseBusy
  | DatabaseLocked
  | Unknown
deriving Inhabited, Repr, DecidableEq
def Gen.outside.ErrorCode.toIdx : Gen.outside.ErrorCode → Int
  | .DatabaseBusy => 0
  | .DatabaseLocked => 1
  | .Unknown => 2

structure Gen.outside.Failure where
  code : Gen.outside.ErrorCode
deriving Inhabited, Repr, DecidableEq

inductive Gen.outside.Type' where
  | Null
  | Integer
  | Real
  | Text
  | Blob
deriving Inhabited, Repr, DecidableEq
def Gen.outside.Type'.toIdx : Gen.outside.Type' → Int
  | .Null => 0
  | .Integer => 1
  | .Real => 2
  | .Text => 3
  | .Blob => 4

inductive Gen.outside.SqlError where
  | QueryReturnedNoRows
  | InvalidQuery
  | InvalidColumnType (f0 : Int) (f1 : String) (f2 : Gen.outside.Type')
  | ToSqlConversionFailure (f0 : String)
  | SqliteFailure (f0 : Gen.outside.Failure) (f1 : (Option String))
  | Other (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.outside.Connection (α : Type) where
  ask : (String → (Array (Gen.outside.ValueRef α)) → (Except Gen.outside.SqlError (Array (Gen.outside.Row α))))
deriving Inhabited

@[nospecialize] def Gen.outside.SqlError.to_string {α : Type} [Num α] (self : Gen.outside.SqlError) : String :=
  match self with | Gen.outside.SqlError.QueryReturnedNoRows => "Query returned no rows" | Gen.outside.SqlError.InvalidQuery => "Query is not read-only" | Gen.outside.SqlError.InvalidColumnType index name _ => "Invalid column type at index: " ++ (toString index) ++ ", name: " ++ name | Gen.outside.SqlError.ToSqlConversionFailure text => text | Gen.outside.SqlError.SqliteFailure _ text => (match text with | some text'1 => text'1 | none => "database is locked") | Gen.outside.SqlError.Other text => text

@[nospecialize] def Gen.outside.cell_of {α : Type} [Num α] (text : String) : (Gen.outside.ValueRef α) := Id.run do
  match Rs.stripPrefix text (Rs.pChar 'i') with
  | some rest =>
    return Gen.outside.ValueRef.Integer ((Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) rest).toOption.getD (0 : Int))
  | _ =>
    pure ()
  match Rs.stripPrefix text (Rs.pChar 'r') with
  | some rest =>
    return Gen.outside.ValueRef.Real (Num.ofBits ((Rs.parseInt 0 (2 ^ 64 - 1) rest).toOption.getD (0 : Int)) : α)
  | _ =>
    pure ()
  match Rs.stripPrefix text (Rs.pChar 't') with
  | some rest =>
    return Gen.outside.ValueRef.Text (Rs.bytes rest)
  | _ =>
    pure ()
  return Gen.outside.ValueRef.Null

@[nospecialize] def Gen.outside.key_of {α : Type} [Num α] (value : (Gen.outside.ValueRef α)) : String :=
  match value with | Gen.outside.ValueRef.Null => "n" | Gen.outside.ValueRef.Integer n => "i" ++ (toString n) | Gen.outside.ValueRef.Real x => "r" ++ (toString (Num.toBits x)) | Gen.outside.ValueRef.Text bytes => "t" ++ (Rs.fromUtf8Lossy bytes) | Gen.outside.ValueRef.Blob _ => "b"

@[nospecialize] def Gen.outside.recorded {α : Type} [Num α] (sql : String) (params : (Array (Gen.outside.ValueRef α))) : (Option (Array (Array String))) :=
  Rs.World.answer sql (params.map (Gen.outside.key_of (α := α)))

@[nospecialize] def Gen.outside.embedded {α : Type} [Num α] : (Gen.outside.Connection α) :=
  ({ ask := fun (sql : String) (params : (Array (Gen.outside.ValueRef α))) => match (Gen.outside.recorded (α := α)) sql params with | some rows => .ok (rows.map (fun (row : (Array String)) => ({ cells := row.map (fun (cell : String) => (Gen.outside.cell_of (α := α)) cell) } : (Gen.outside.Row α)))) | none => .error (Gen.outside.SqlError.Other "the query is not in the record") } : (Gen.outside.Connection α))

structure Gen.outside.File where
  bytes : (Array Int)
  at' : Int
deriving Inhabited, Repr, DecidableEq

inductive Gen.outside.ErrorKind where
  | NotFound
  | PermissionDenied
  | AlreadyExists
  | InvalidData
  | InvalidInput
  | UnexpectedEof
  | Interrupted
  | Other
  | ConnectionReset
  | ConnectionAborted
  | BrokenPipe
  | TimedOut
  | WouldBlock
deriving Inhabited, Repr, DecidableEq
def Gen.outside.ErrorKind.toIdx : Gen.outside.ErrorKind → Int
  | .NotFound => 0
  | .PermissionDenied => 1
  | .AlreadyExists => 2
  | .InvalidData => 3
  | .InvalidInput => 4
  | .UnexpectedEof => 5
  | .Interrupted => 6
  | .Other => 7
  | .ConnectionReset => 8
  | .ConnectionAborted => 9
  | .BrokenPipe => 10
  | .TimedOut => 11
  | .WouldBlock => 12

structure Gen.outside.IoError where
  code : Gen.outside.ErrorKind
  text : String
deriving Inhabited, Repr, DecidableEq

structure Gen.outside.Statement (α : Type) where
  base : (Gen.outside.Connection α)
  sql : String
deriving Inhabited

@[nospecialize] def Gen.outside.Connection.prepare {α : Type} [Num α] (self : (Gen.outside.Connection α)) (sql : String) : (Except Gen.outside.SqlError (Gen.outside.Statement α)) :=
  .ok ({ base := self, sql := sql } : (Gen.outside.Statement α))

@[nospecialize] def Gen.outside.Row.get_ref {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Gen.outside.ValueRef α)) :=
  Rs.okOr (Rs.getO self.cells index) Gen.outside.SqlError.InvalidQuery

@[nospecialize] def Gen.outside.Row.get_text {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError String) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Text bytes =>
    return Rs.fromUtf8Lossy bytes
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

structure Gen.outside.Rows (α : Type) where
  left : (Array (Gen.outside.Row α))
deriving Inhabited

@[nospecialize] def Gen.outside.Rows.next {α : Type} [Num α] (self : (Gen.outside.Rows α)) : (Except Gen.outside.SqlError ((Option (Gen.outside.Row α)) × (Gen.outside.Rows α))) := do
  let mut self := self
  let first := Rs.getO self.left 0
  self := ({ self with left := Rs.slice self.left (1 : Int) (Int.ofNat self.left.size) } : (Gen.outside.Rows α))
  return (first, self)

@[nospecialize] def Gen.outside.Statement.query {α : Type} [Num α] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) : (Except Gen.outside.SqlError (Gen.outside.Rows α)) := do
  let t'1 ← self.base.ask self.sql params
  let left := t'1
  return ({ left := left } : (Gen.outside.Rows α))

@[nospecialize] def Gen.outside.answered {α : Type} [Num α] (source : String) (sql : String) (params : (Array (Gen.outside.ValueRef α))) : (Option (Array (Array String))) :=
  Rs.World.answered source sql (params.map (Gen.outside.key_of (α := α)))

@[nospecialize] def Gen.outside.database {α : Type} [Num α] (source : String) : (Gen.outside.Connection α) :=
  ({ ask := fun (sql : String) (params : (Array (Gen.outside.ValueRef α))) => match (Gen.outside.answered (α := α)) source sql params with | some rows => .ok (rows.map (fun (row : (Array String)) => ({ cells := row.map (fun (cell : String) => (Gen.outside.cell_of (α := α)) cell) } : (Gen.outside.Row α)))) | none => .error (Gen.outside.SqlError.Other "the database does not answer") } : (Gen.outside.Connection α))

@[nospecialize] def Gen.outside.is_file {α : Type} [Num α] (path : String) : Bool :=
  Rs.World.isFile path

@[nospecialize] def Gen.outside.Connection.open_with_flags {α : Type} [Num α] (path : String) (flags : Int) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  if ((path ≠ ":memory:") ∧ ((Int.tmod (Int.tdiv flags (4 : Int)) (2 : Int)) = (0 : Int))) ∧ (¬ (((Gen.outside.is_file (α := α)) path) = true)) then
    throw (Gen.outside.SqlError.Other "unable to open database file")
  return (Gen.outside.database (α := α)) path

@[nospecialize] def Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX {α : Type} [Num α] : Int :=
  (32768 : Int)

@[nospecialize] def Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY {α : Type} [Num α] : Int :=
  (1 : Int)

@[nospecialize] def Gen.outside.Connection.execute {α : Type} [Num α] (self : (Gen.outside.Connection α)) (sql : String) (params : (Array (Gen.outside.ValueRef α))) : (Except Gen.outside.SqlError Int) := do
  let t'1 ← self.ask sql params
  let rows := t'1
  return Int.ofNat rows.size

@[nospecialize] def Gen.outside.Connection.query_row {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.outside.Connection α)) (sql : String) (params : (Array (Gen.outside.ValueRef α))) (read : ((Gen.outside.Row α) → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError T') := do
  let t'1 ← self.ask sql params
  let rows := t'1
  match Rs.getO rows 0 with
  | some row =>
    read row
  | none =>
    throw Gen.outside.SqlError.QueryReturnedNoRows

@[nospecialize] def Gen.outside.Row.get_int {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError Int) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Integer value =>
    return value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.Connection.execute_batch {α : Type} [Num α] (self : (Gen.outside.Connection α)) (sql : String) : (Except Gen.outside.SqlError Unit) := do
  let t'1 ← Gen.outside.Connection.execute (α := α) self sql #[]
  return ()

@[nospecialize] def Gen.outside.Statement.query_map {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) (read : ((Gen.outside.Row α) → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError T'))) := do
  let t'1 ← self.base.ask self.sql params
  let left := t'1
  return left.map (fun (row : (Gen.outside.Row α)) => read row)

@[nospecialize] def Gen.outside.OpenFlags.SQLITE_OPEN_READ_WRITE {α : Type} [Num α] : Int :=
  (2 : Int)

@[nospecialize] def Gen.outside.OpenFlags.SQLITE_OPEN_URI {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.outside.named {α : Type} [Num α] (bytes : (Array Int)) : String :=
  Rs.World.named bytes

@[nospecialize] def Gen.outside.Connection.with_image {α : Type} [Num α] (self : (Gen.outside.Connection α)) (schema : String) (bytes : (Array Int)) : (Gen.outside.Connection α) :=
  (let before := self; let image := (Gen.outside.database (α := α)) (schema ++ "=" ++ ((Gen.outside.named (α := α)) bytes)); ({ ask := fun (sql : String) (params : (Array (Gen.outside.ValueRef α))) => match image.ask sql params with | .ok rows => .ok rows | .error _ => before.ask sql params } : (Gen.outside.Connection α)))

structure Gen.outside.DecompressorOxide where
  fed : (Array Int)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.IoError.new {α : Type} [Num α] (code : Gen.outside.ErrorKind) (text : String) : Gen.outside.IoError :=
  ({ code := code, text := text } : Gen.outside.IoError)

@[nospecialize] def Gen.outside.file_bytes {α : Type} [Num α] (path : String) : (Option (Array Int)) :=
  Rs.World.files path

@[nospecialize] def Gen.outside.File.open' {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError Gen.outside.File) :=
  match (Gen.outside.file_bytes (α := α)) path with | some bytes => .ok ({ bytes := bytes, at' := (0 : Int) } : Gen.outside.File) | none => .error ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.NotFound "No such file or directory (os error 2)")

@[nospecialize] def Gen.outside.File.read_exact_at {α : Type} [Num α] (self : Gen.outside.File) (len : Int) (offset : Int) : (Except Gen.outside.IoError (Array Int)) := do
  let from' := offset
  if (from' + len) > (Int.ofNat self.bytes.size) then
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.UnexpectedEof "failed to fill whole buffer")
  return Rs.slice self.bytes from' (from' + len)

@[nospecialize] def Gen.outside.address_of {α : Type} [Num α] (bytes : (Array Int)) : Int :=
  Rs.World.addressOf bytes

@[nospecialize] def Gen.outside.inode {α : Type} [Num α] (path : String) : Int :=
  Rs.World.inode path

@[nospecialize] def Gen.outside.read {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError (Array Int)) :=
  match (Gen.outside.file_bytes (α := α)) path with | some bytes => .ok bytes | none => .error ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.NotFound "No such file or directory (os error 2)")

@[nospecialize] def Gen.outside.read_to_string {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError String) := do
  let t'1 ← (Gen.outside.read (α := α)) path
  let bytes := t'1
  match Rs.fromUtf8 bytes with
  | .ok text =>
    return text
  | .error _ =>
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.InvalidData "stream did not contain valid UTF-8")

inductive Gen.outside.TINFLStatus where
  | Done
  | NeedsMoreInput
  | HasMoreOutput
deriving Inhabited, Repr, DecidableEq
def Gen.outside.TINFLStatus.toIdx : Gen.outside.TINFLStatus → Int
  | .Done => 0
  | .NeedsMoreInput => 1
  | .HasMoreOutput => 2

@[nospecialize] def Gen.outside.TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF {α : Type} [Num α] : Int :=
  (4 : Int)

@[nospecialize] def Gen.outside.inflated {α : Type} [Num α] (stream : (Array Int)) (before : (Array Int)) : (Option (Array Int)) :=
  Rs.World.inflated stream before

@[nospecialize] def Gen.outside.decompress {α : Type} [Num α] (decoder : Gen.outside.DecompressorOxide) (stream : (Array Int)) (out : (Array Int)) (from' : Int) (u_flags : Int) : ((Gen.outside.TINFLStatus × Int × Int) × Gen.outside.DecompressorOxide × (Array Int)) := Id.run do
  let mut decoder := decoder
  let mut out := out
  decoder := ({ decoder with fed := decoder.fed ++ stream } : Gen.outside.DecompressorOxide)
  let before := Rs.slice out (0 : Int) from'
  match (Gen.outside.inflated (α := α)) decoder.fed before with
  | some bytes =>
    if (from' + (Int.ofNat bytes.size)) > (Int.ofNat out.size) then
      return ((Gen.outside.TINFLStatus.HasMoreOutput, Int.ofNat stream.size, (0 : Int)), decoder, out)
    for (slot, byte) in bytes.mapIdx fun k x => ((k : Int), x) do
      out := Rs.setIdx out (from' + slot) byte
    return ((Gen.outside.TINFLStatus.Done, Int.ofNat stream.size, Int.ofNat bytes.size), decoder, out)
  | none =>
    return ((Gen.outside.TINFLStatus.NeedsMoreInput, Int.ofNat stream.size, (0 : Int)), decoder, out)

@[nospecialize] def Gen.outside.TINFL_FLAG_HAS_MORE_INPUT {α : Type} [Num α] : Int :=
  (2 : Int)

@[nospecialize] def Gen.outside.has_vfs {α : Type} [Num α] (name : String) : Bool :=
  Rs.World.hasVfs name

@[nospecialize] def Gen.outside.Connection.open_with_flags_and_vfs {α : Type} [Num α] (path : String) (flags : Int) (vfs : String) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  if ¬ (((Gen.outside.has_vfs (α := α)) vfs) = true) then
    throw (Gen.outside.SqlError.Other ("no such vfs: " ++ vfs))
  if (vfs = "proj-rs-exe") ∧ ((Rs.startsWith path (Rs.pStr "file:proj-rs-embedded?")) = true) then
    if (Int.tmod flags (2 : Int)) = (1 : Int) then
      return Gen.outside.embedded (α := α)
    else
      throw (Gen.outside.SqlError.Other "unable to open database file")
  (Gen.outside.Connection.open_with_flags (α := α)) path flags

@[nospecialize] def Gen.outside.OpenFlags.default' {α : Type} [Num α] : Int :=
  (((2 : Int) + (4 : Int)) + (64 : Int)) + (32768 : Int)

@[nospecialize] def Gen.outside.Connection.backup {α : Type} [Num α] (self : (Gen.outside.Connection α)) (target : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  let t'1 ← target.ask "backup" #[]
  return self

@[nospecialize] def Gen.outside.environment {α : Type} [Num α] (name : String) : (Option String) :=
  Rs.World.environment name

@[nospecialize] def Gen.outside.var {α : Type} [Num α] (name : String) : (Except Unit String) :=
  match (Gen.outside.environment (α := α)) name with | some text => .ok text | none => .error ()

@[nospecialize] def Gen.outside.OpenFlags.SQLITE_OPEN_FULL_MUTEX {α : Type} [Num α] : Int :=
  (65536 : Int)

@[nospecialize] def Gen.outside.Row.column_count {α : Type} [Num α] (self : (Gen.outside.Row α)) : Int :=
  Int.ofNat self.cells.size

@[nospecialize] def Gen.outside.is_dir {α : Type} [Num α] (path : String) : Bool :=
  Rs.World.isDir path

@[nospecialize] def Gen.outside.var_os {α : Type} [Num α] (name : String) : (Option String) :=
  (Gen.outside.environment (α := α)) name

@[nospecialize] def Gen.outside.Connection.prepare_cached {α : Type} [Num α] (self : (Gen.outside.Connection α)) (sql : String) : (Except Gen.outside.SqlError (Gen.outside.Statement α)) :=
  Gen.outside.Connection.prepare (α := α) self sql

@[nospecialize] def Gen.outside.Row.get_text_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option String)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Text bytes =>
    return some (Rs.fromUtf8Lossy bytes)
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.Statement.query_row {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) (read : ((Gen.outside.Row α) → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError T') :=
  (Gen.outside.Connection.query_row (α := α) self.base self.sql params read : (Except Gen.outside.SqlError T'))

@[nospecialize] def Gen.outside.File.read_to_end {α : Type} [Num α] (self : Gen.outside.File) (out : (Array Int)) : (Except Gen.outside.IoError (Int × Gen.outside.File × (Array Int))) := do
  let mut self := self
  let mut out := out
  let from' := Rs.imin self.at' (Int.ofNat self.bytes.size)
  let rest := Rs.slice self.bytes from' (Int.ofNat self.bytes.size)
  self := ({ self with at' := Int.ofNat self.bytes.size } : Gen.outside.File)
  out := out ++ rest
  return ((Int.ofNat self.bytes.size) - from', self, out)

inductive Gen.outside.SeekFrom where
  | Start (f0 : Int)
  | End (f0 : Int)
  | Current (f0 : Int)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.File.seek {α : Type} [Num α] (self : Gen.outside.File) (to : Gen.outside.SeekFrom) : (Except Gen.outside.IoError (Int × Gen.outside.File)) := do
  let mut self := self
  let size := Rs.wrapI 64 (Int.ofNat self.bytes.size)
  let next := match to with | Gen.outside.SeekFrom.Start n => Rs.wrapI 64 n | Gen.outside.SeekFrom.End n => size + n | Gen.outside.SeekFrom.Current n => (Rs.wrapI 64 self.at') + n
  if next < (0 : Int) then
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.InvalidInput "Invalid argument (os error 22)")
  self := ({ self with at' := Rs.wrapU 64 next } : Gen.outside.File)
  return (self.at', self)

@[nospecialize] def Gen.outside.Row.get_int_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.Connection.last_insert_rowid {α : Type} [Num α] (self : (Gen.outside.Connection α)) : Int :=
  match self.ask "last_insert_rowid" #[] with | .ok rows => Rs.wrapI 64 (Int.ofNat rows.size) | .error _ => (0 : Int)

@[nospecialize] def Gen.outside.optional {α : Type} [Num α] {T' : Type} [Inhabited T'] (result : (Except Gen.outside.SqlError T')) : (Except Gen.outside.SqlError (Option T')) :=
  match result with | .ok value => .ok (some value) | .error Gen.outside.SqlError.QueryReturnedNoRows => .ok none | .error error => .error error

@[nospecialize] def Gen.outside.cache_base {α : Type} [Num α] (path : String) : (Gen.outside.Connection α) :=
  (Gen.outside.database (α := α)) path

@[nospecialize] def Gen.outside.cache_opens {α : Type} [Num α] (path : String) : Bool :=
  Rs.World.cacheOpens path

@[nospecialize] def Gen.outside.Row.get_bytes {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Array Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Blob value =>
    return value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.unix_seconds {α : Type} [Num α] : Int :=
  Rs.World.seconds

@[nospecialize] def Gen.outside.IoError.other {α : Type} [Num α] (text : String) : Gen.outside.IoError :=
  ({ code := Gen.outside.ErrorKind.Other, text := text } : Gen.outside.IoError)

@[nospecialize] def Gen.outside.byte_at {α : Type} [Num α] (bytes : (Array Int)) (at' : Int) : Int :=
  match Rs.getO bytes (Rs.wrapU 64 at') with | some byte => byte | none => (0 : Int)

@[nospecialize] def Gen.outside.number_at {α : Type} [Num α] (bytes : (Array Int)) (big : Bool) (at' : Int) (len : Int) : Int := Id.run do
  let mut out := (0 : Int)
  for k in Rs.rangeI (0 : Int) len do
    let step := if big = true then k else ((len - (1 : Int)) - k)
    out := (out * (256 : Int)) + ((Gen.outside.byte_at (α := α)) bytes (at' + step))
  return out

structure Gen.outside.TiffEntry where
  tag : Int
  kind : Int
  count : Int
  at' : Int
deriving Inhabited, Repr, DecidableEq

structure Gen.outside.Decoder where
  bytes : (Array Int)
  big : Bool
  next : Int
  entries : (Array Gen.outside.TiffEntry)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.size_of_kind {α : Type} [Num α] (kind : Int) : Int :=
  match kind with | 1 | 2 | 6 | 7 => (1 : Int) | 3 | 8 => (2 : Int) | 4 | 9 | 11 => (4 : Int) | 5 | 10 | 12 => (8 : Int) | _ => (0 : Int)

@[nospecialize] def Gen.outside.Decoder.at_next {α : Type} [Num α] (self : Gen.outside.Decoder) : (Except Unit Gen.outside.Decoder) := do
  let at' := self.next
  let size := Rs.wrapI 64 (Int.ofNat self.bytes.size)
  if (at' = (0 : Int)) ∨ ((at' + (2 : Int)) > size) then
    throw ()
  let count := (Gen.outside.number_at (α := α)) self.bytes self.big at' (2 : Int)
  if (((at' + (2 : Int)) + (count * (12 : Int))) + (4 : Int)) > size then
    throw ()
  let mut entries : (Array Gen.outside.TiffEntry) := #[]
  for k in Rs.rangeI (0 : Int) count do
    let e := (at' + (2 : Int)) + (k * (12 : Int))
    let kind := (Gen.outside.number_at (α := α)) self.bytes self.big (e + (2 : Int)) (2 : Int)
    let n := (Gen.outside.number_at (α := α)) self.bytes self.big (e + (4 : Int)) (4 : Int)
    let inline := decide ((((Gen.outside.size_of_kind (α := α)) kind) * n) ≤ (4 : Int))
    let place := if inline = true then (e + (8 : Int)) else ((Gen.outside.number_at (α := α)) self.bytes self.big (e + (8 : Int)) (4 : Int))
    entries := entries.push ({ tag := (Gen.outside.number_at (α := α)) self.bytes self.big e (2 : Int), kind := kind, count := n, at' := place } : Gen.outside.TiffEntry)
  let next := (Gen.outside.number_at (α := α)) self.bytes self.big ((at' + (2 : Int)) + (count * (12 : Int))) (4 : Int)
  return ({ bytes := self.bytes, big := self.big, next := next, entries := entries } : Gen.outside.Decoder)

@[nospecialize] def Gen.outside.Decoder.of {α : Type} [Num α] (bytes : (Array Int)) : (Except Unit Gen.outside.Decoder) := do
  let big := (decide (((Gen.outside.byte_at (α := α)) bytes (0 : Int)) = (77 : Int))) && (decide (((Gen.outside.byte_at (α := α)) bytes (1 : Int)) = (77 : Int)))
  let little := (decide (((Gen.outside.byte_at (α := α)) bytes (0 : Int)) = (73 : Int))) && (decide (((Gen.outside.byte_at (α := α)) bytes (1 : Int)) = (73 : Int)))
  if (¬ (big = true)) ∧ (¬ (little = true)) then
    throw ()
  if ((Gen.outside.number_at (α := α)) bytes big (2 : Int) (2 : Int)) ≠ (42 : Int) then
    throw ()
  let first := (Gen.outside.number_at (α := α)) bytes big (4 : Int) (4 : Int)
  let empty : (Array Gen.outside.TiffEntry) := #[]
  let start := ({ bytes := bytes, big := big, next := first, entries := empty } : Gen.outside.Decoder)
  Gen.outside.Decoder.at_next (α := α) start

inductive Gen.outside.Tag where
  | NewSubfileType
  | ImageWidth
  | ImageLength
  | BitsPerSample
  | Compression
  | FillOrder
  | PhotometricInterpretation
  | StripOffsets
  | SamplesPerPixel
  | RowsPerStrip
  | StripByteCounts
  | PlanarConfiguration
  | Predictor
  | TileWidth
  | TileLength
  | TileOffsets
  | TileByteCounts
  | SampleFormat
  | Unknown (f0 : Int)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.Tag.code {α : Type} [Num α] (self : Gen.outside.Tag) : Int :=
  match self with | Gen.outside.Tag.NewSubfileType => (254 : Int) | Gen.outside.Tag.ImageWidth => (256 : Int) | Gen.outside.Tag.ImageLength => (257 : Int) | Gen.outside.Tag.BitsPerSample => (258 : Int) | Gen.outside.Tag.Compression => (259 : Int) | Gen.outside.Tag.FillOrder => (266 : Int) | Gen.outside.Tag.PhotometricInterpretation => (262 : Int) | Gen.outside.Tag.StripOffsets => (273 : Int) | Gen.outside.Tag.SamplesPerPixel => (277 : Int) | Gen.outside.Tag.RowsPerStrip => (278 : Int) | Gen.outside.Tag.StripByteCounts => (279 : Int) | Gen.outside.Tag.PlanarConfiguration => (284 : Int) | Gen.outside.Tag.Predictor => (317 : Int) | Gen.outside.Tag.TileWidth => (322 : Int) | Gen.outside.Tag.TileLength => (323 : Int) | Gen.outside.Tag.TileOffsets => (324 : Int) | Gen.outside.Tag.TileByteCounts => (325 : Int) | Gen.outside.Tag.SampleFormat => (339 : Int) | Gen.outside.Tag.Unknown code => code

inductive Gen.outside.Value (α : Type) where
  | Unsigned (f0 : Int)
  | Double (f0 : α)
  | Ascii (f0 : String)
  | List (f0 : (Array (Gen.outside.Value α)))

instance Gen.outside.Value.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.outside.Value α) := ⟨.Unsigned default⟩

@[nospecialize] def Gen.outside.Decoder.find_tag {α : Type} [Num α] (self : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit (Option (Gen.outside.Value α))) := do
  let code := Gen.outside.Tag.code (α := α) tag
  for entry in self.entries do
    if entry.tag ≠ code then
      continue
    let size := (Gen.outside.size_of_kind (α := α)) entry.kind
    if (size = (0 : Int)) ∨ ((entry.at' + (size * entry.count)) > (Rs.wrapI 64 (Int.ofNat self.bytes.size))) then
      throw ()
    if entry.kind = (2 : Int) then
      let mut text : (Array Int) := #[]
      for k in Rs.rangeI (0 : Int) entry.count do
        let byte := (Gen.outside.byte_at (α := α)) self.bytes (entry.at' + k)
        if byte = (0 : Int) then
          break
        text := text.push (Rs.wrapU 8 byte)
      return some (Gen.outside.Value.Ascii (Rs.fromUtf8Lossy text))
    let mut items : (Array (Gen.outside.Value α)) := #[]
    for k in Rs.rangeI (0 : Int) entry.count do
      let n := (Gen.outside.number_at (α := α)) self.bytes self.big (entry.at' + (k * size)) size
      items := items.push (if entry.kind = (12 : Int) then (Gen.outside.Value.Double (Num.ofBits (Rs.wrapU 64 n) : α)) else (Gen.outside.Value.Unsigned (Rs.wrapU 64 n)))
    if entry.count = (1 : Int) then
      return some (Rs.idx items (0 : Int))
    return some (Gen.outside.Value.List items)
  return none

@[nospecialize] def Gen.outside.Value.into_u32 {α : Type} [Num α] (self : (Gen.outside.Value α)) : (Except Unit Int) :=
  match self with | Gen.outside.Value.Unsigned n => Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ n ∧ n ≤ (2 ^ 32 - 1) then Except.ok n else Except.error ()) | _ => .error ()

@[nospecialize] def Gen.outside.Decoder.get_tag_u32 {α : Type} [Num α] (self : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit Int) := do
  let t'1 ← Gen.outside.Decoder.find_tag (α := α) self tag
  match t'1 with
  | some value =>
    Gen.outside.Value.into_u32 (α := α) value
  | none =>
    throw ()

@[nospecialize] def Gen.outside.Decoder.chunk_dimensions {α : Type} [Num α] (self : Gen.outside.Decoder) : (Int × Int) :=
  (let width := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.ImageWidth).toOption.getD (0 : Int); let height := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.ImageLength).toOption.getD (0 : Int); match Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.TileWidth with | .ok tile => (tile, (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.TileLength).toOption.getD (0 : Int)) | .error _ => (width, Rs.imin ((Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.RowsPerStrip).toOption.getD height) height))

@[nospecialize] def Gen.outside.Decoder.chunk_data_dimensions {α : Type} [Num α] (self : Gen.outside.Decoder) (index : Int) : (Int × Int) :=
  (let width := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.ImageWidth).toOption.getD (0 : Int); let height := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.ImageLength).toOption.getD (0 : Int); let (tile_w, tile_h) := Gen.outside.Decoder.chunk_dimensions (α := α) self; let across := Int.tdiv (width + tile_w - 1) tile_w; let down := Int.tdiv (height + tile_h - 1) tile_h; let local' := Int.tmod index (across * down); let col := Int.tmod local' across; let row := Int.tdiv local' across; (Rs.imin (width - (col * tile_w)) tile_w, Rs.imin (height - (row * tile_h)) tile_h))

@[nospecialize] def Gen.outside.Value.into_u64 {α : Type} [Num α] (self : (Gen.outside.Value α)) : (Except Unit Int) :=
  match self with | Gen.outside.Value.Unsigned n => .ok n | _ => .error ()

@[nospecialize] def Gen.outside.Value.items {α : Type} [Num α] (self : (Gen.outside.Value α)) : (Array (Gen.outside.Value α)) :=
  match self with | Gen.outside.Value.List items => items | other => #[other]

@[nospecialize] def Gen.outside.Value.into_u64_vec {α : Type} [Num α] (self : (Gen.outside.Value α)) : (Except Unit (Array Int)) := do
  let mut out : (Array Int) := #[]
  for item in Gen.outside.Value.items (α := α) self do
    let t'1 ← Gen.outside.Value.into_u64 (α := α) item
    out := out.push t'1
  return out

@[nospecialize] def Gen.outside.Decoder.get_tag_u64_vec {α : Type} [Num α] (self : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit (Array Int)) := do
  let t'1 ← Gen.outside.Decoder.find_tag (α := α) self tag
  match t'1 with
  | some value =>
    Gen.outside.Value.into_u64_vec (α := α) value
  | none =>
    throw ()

inductive Gen.outside.DecodingResult (α : Type) where
  | F32 (f0 : (Array α))
deriving Inhabited

@[nospecialize] def Gen.outside.first_of {α : Type} [Num α] (value : (Option (Gen.outside.Value α))) : (Except Unit Int) :=
  match value with | some (Gen.outside.Value.List items) => (match Rs.getO items 0 with | some item => Gen.outside.Value.into_u32 (α := α) item | none => .error ()) | some other => Gen.outside.Value.into_u32 (α := α) other | none => .error ()

@[nospecialize] def Gen.outside.Decoder.seek_to_image {α : Type} [Num α] (self : Gen.outside.Decoder) (index : Int) : (Except Unit Gen.outside.Decoder) := do
  let mut self := self
  let t'1 ← (Gen.outside.Decoder.of (α := α)) self.bytes
  let mut here := t'1
  for _ in Rs.rangeI (0 : Int) index do
    let t'2 ← Gen.outside.Decoder.at_next (α := α) here
    here := t'2
  self := here
  return self

@[nospecialize] def Gen.outside.Decoder.more_images {α : Type} [Num α] (self : Gen.outside.Decoder) : Bool :=
  decide (self.next ≠ (0 : Int))

@[nospecialize] def Gen.outside.Decoder.next_image {α : Type} [Num α] (self : Gen.outside.Decoder) : (Except Unit Gen.outside.Decoder) := do
  let mut self := self
  let t'1 ← Gen.outside.Decoder.at_next (α := α) self
  let there := t'1
  self := there
  return self

@[nospecialize] def Gen.outside.Decoder.dimensions {α : Type} [Num α] (self : Gen.outside.Decoder) : (Except Unit (Int × Int)) := do
  let t'1 ← Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.ImageWidth
  let t'2 ← Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.ImageLength
  return (t'1, t'2)

@[nospecialize] def Gen.outside.Tag.from_u16_exhaustive {α : Type} [Num α] (code : Int) : Gen.outside.Tag :=
  Gen.outside.Tag.Unknown code

@[nospecialize] def Gen.outside.Decoder.inner {α : Type} [Num α] (self : Gen.outside.Decoder) : (Array Int) :=
  self.bytes

@[nospecialize] def Gen.outside.Value.into_f64_vec {α : Type} [Num α] (self : (Gen.outside.Value α)) : (Except Unit (Array α)) := do
  let mut out : (Array α) := #[]
  for item in Gen.outside.Value.items (α := α) self do
    match item with
    | Gen.outside.Value.Double x =>
      out := out.push x
    | _ =>
      throw ()
  return out

@[nospecialize] def Gen.outside.Value.into_u16_vec {α : Type} [Num α] (self : (Gen.outside.Value α)) : (Except Unit (Array Int)) := do
  let mut out : (Array Int) := #[]
  for item in Gen.outside.Value.items (α := α) self do
    let t'1 ← Gen.outside.Value.into_u64 (α := α) item
    let n := t'1
    let t'2 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ n ∧ n ≤ (2 ^ 16 - 1) then Except.ok n else Except.error ())
    out := out.push t'2
  return out

@[nospecialize] def Gen.outside.Value.into_string {α : Type} [Num α] (self : (Gen.outside.Value α)) : (Except Unit String) :=
  match self with | Gen.outside.Value.Ascii text => .ok text | _ => .error ()

@[nospecialize] def Gen.outside.Connection.of_bytes {α : Type} [Num α] (bytes : (Array Int)) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) :=
  .ok ((Gen.outside.database (α := α)) ((Gen.outside.named (α := α)) bytes))

@[nospecialize] def Gen.outside.Row.get_real {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError α) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Real value =>
    return value
  | Gen.outside.ValueRef.Integer value =>
    return (Num.ofInt value : α)
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.IoError.to_string {α : Type} [Num α] (self : Gen.outside.IoError) : String :=
  self.text

structure Gen.outside.Sink where
  bytes : (Array Int)
  open' : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.Sink.print {α : Type} [Num α] (self : Gen.outside.Sink) (text : String) : Gen.outside.Sink := Id.run do
  let mut self := self
  if self.open' = true then
    self := ({ self with bytes := self.bytes ++ (Rs.bytes text) } : Gen.outside.Sink)
  return self

@[nospecialize] def Gen.outside.Sink.write_all {α : Type} [Num α] (self : Gen.outside.Sink) (bytes : (Array Int)) : (Except Gen.outside.IoError Gen.outside.Sink) := do
  let mut self := self
  if ¬ (self.open' = true) then
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.PermissionDenied "Permission denied (os error 13)")
  self := ({ self with bytes := self.bytes ++ bytes } : Gen.outside.Sink)
  return self

@[nospecialize] def Gen.outside.File.read_until {α : Type} [Num α] (self : Gen.outside.File) (last : Int) (out : (Array Int)) : (Except Gen.outside.IoError (Int × Gen.outside.File × (Array Int))) := do
  let mut self := self
  let mut out := out
  let from' := Rs.imin self.at' (Int.ofNat self.bytes.size)
  let mut to := from'
  for _ in [0:Rs.loopFuel] do
    if ¬ (to < (Int.ofNat self.bytes.size)) then break
    to := to + (1 : Int)
    if (Rs.idx self.bytes (to - (1 : Int))) = last then
      break
  let read := Rs.slice self.bytes from' to
  self := ({ self with at' := to } : Gen.outside.File)
  out := out ++ read
  return (to - from', self, out)

@[nospecialize] def Gen.outside.Sink.flush {α : Type} [Num α] (self : Gen.outside.Sink) : (Except Gen.outside.IoError Gen.outside.Sink) := do
  let mut self := self
  return self

@[nospecialize] def Gen.outside.writable {α : Type} [Num α] (path : String) : Bool :=
  Rs.World.writable path

@[nospecialize] def Gen.outside.if_writable {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError Unit) :=
  if ((Gen.outside.writable (α := α)) path) = true then (.ok ()) else (.error ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.PermissionDenied "Permission denied (os error 13)"))

@[nospecialize] def Gen.outside.File.create {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError Gen.outside.Sink) := do
  let t'1 ← (Gen.outside.if_writable (α := α)) path
  return ({ bytes := #[], open' := true } : Gen.outside.Sink)

@[nospecialize] def Gen.outside.arguments {α : Type} [Num α] : (Array String) :=
  Rs.World.arguments

@[nospecialize] def Gen.outside.Row.get_real_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option α)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Real value =>
    return some value
  | Gen.outside.ValueRef.Integer value =>
    return some (Num.ofInt value : α)
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

structure Gen.outside.NulError where
  at' : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.CString.new {α : Type} [Num α] (text : String) : (Except Gen.outside.NulError String) :=
  match ((Rs.bytes text).findIdx? (fun (b : Int) => decide (b = (0 : Int)))).map Int.ofNat with | some at' => .error ({ at' := at' } : Gen.outside.NulError) | none => .ok text

@[nospecialize] def Gen.outside.NulError.fmt {α : Type} [Num α] (self : Gen.outside.NulError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ("nul byte found in provided data at position: " ++ (toString self.at'))
  .ok ()
  return f

@[nospecialize] def Gen.outside.file_stem {α : Type} [Num α] (path : String) : (Option String) := do
  let t'1 ← Rs.fileName path
  let name := t'1
  match Rs.rfind name (Rs.pChar '.') with
  | some 0 | none =>
    some name
  | some at' =>
    some (Rs.sliceStr name 0 at')

structure Gen.outside.Utf8Error where
  text : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.File.lines {α : Type} [Num α] (self : Gen.outside.File) : ((Array (Except Gen.outside.IoError String)) × Gen.outside.File) := Id.run do
  let mut self := self
  let mut lines : (Array (Except Gen.outside.IoError String)) := #[]
  for _ in [0:Rs.loopFuel] do
    if ¬ (self.at' < (Int.ofNat self.bytes.size)) then break
    let mut line : (Array Int) := #[]
    let t'4 := Gen.outside.File.read_until (α := α) self (10 : Int) line
    match t'4 with
    | .ok (t'1, t'2, t'3) =>
      self := t'2
      line := t'3
    | .error _ => pure ()
    if (line.back?) = (some (10 : Int)) then
      let t'5 := line.back?
      line := line.pop
      if (line.back?) = (some (13 : Int)) then
        let t'6 := line.back?
        line := line.pop
    lines := lines.push (match Rs.fromUtf8 line with | .ok text => .ok text | .error _ => .error ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.InvalidData "stream did not contain valid UTF-8"))
  return (lines, self)

@[nospecialize] def Gen.outside.IoError.raw_os_error {α : Type} [Num α] (self : Gen.outside.IoError) : (Option Int) :=
  match self.code with | Gen.outside.ErrorKind.NotFound => some (2 : Int) | Gen.outside.ErrorKind.PermissionDenied => some (13 : Int) | Gen.outside.ErrorKind.InvalidInput => some (22 : Int) | _ => none

@[nospecialize] def Gen.outside.number_bytes {α : Type} [Num α] (value : α) : (Array Int) := Id.run do
  let mut bits := Num.toBits value
  let mut bytes : (Array Int) := #[]
  for _ in Rs.rangeI (0 : Int) (8 : Int) do
    bytes := bytes.push (Rs.wrapU 8 (Int.tmod bits (256 : Int)))
    bits := Int.tdiv bits (256 : Int)
  return bytes

@[nospecialize] def Gen.outside.Connection.pragma_update {α : Type} [Num α] (self : (Gen.outside.Connection α)) (u_schema : (Option String)) (name : String) (u_value : String) : (Except Gen.outside.SqlError Unit) := do
  let t'1 ← Gen.outside.Connection.execute (α := α) self name #[]
  return ()

@[nospecialize] def Gen.outside.create_dir_all {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError Unit) :=
  if ((Gen.outside.is_dir (α := α)) path) = true then (.ok ()) else ((Gen.outside.if_writable (α := α)) path)

@[nospecialize] def Gen.outside.remove_file {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError Unit) :=
  (Gen.outside.if_writable (α := α)) path

@[nospecialize] def Gen.outside.rename {α : Type} [Num α] (u_from : String) (to : String) : (Except Gen.outside.IoError Unit) :=
  (Gen.outside.if_writable (α := α)) to

@[nospecialize] def Gen.outside.write {α : Type} [Num α] (path : String) (u_bytes : (Array Int)) : (Except Gen.outside.IoError Unit) :=
  (Gen.outside.if_writable (α := α)) path

@[nospecialize] def Gen.outside.spawned {α : Type} [Num α] (program : String) (args : (Array String)) : Bool :=
  Rs.World.spawned program args

@[nospecialize] def Gen.outside.split_paths {α : Type} [Num α] (paths : String) : (Array String) :=
  (Rs.split paths (Rs.pChar ':')).map (fun (x__ : String) => x__)

@[nospecialize] def Gen.outside.elapsed {α : Type} [Num α] (count : Int) : Int :=
  Rs.World.elapsed count

structure Gen.outside.Stream where
  peer : String
  sent : Gen.outside.Sink
  answer : Gen.outside.File
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.cut {α : Type} [Num α] (peer : String) (sent : (Array Int)) : (Option Int) :=
  Rs.World.cut peer sent

@[nospecialize] def Gen.outside.system_error {α : Type} [Num α] (code : Int) : Gen.outside.IoError :=
  (let kind := match code with | 2 => Gen.outside.ErrorKind.NotFound | 11 => Gen.outside.ErrorKind.WouldBlock | 13 => Gen.outside.ErrorKind.PermissionDenied | 32 => Gen.outside.ErrorKind.BrokenPipe | 103 => Gen.outside.ErrorKind.ConnectionAborted | 104 => Gen.outside.ErrorKind.ConnectionReset | 110 => Gen.outside.ErrorKind.TimedOut | _ => Gen.outside.ErrorKind.Other; (Gen.outside.IoError.new (α := α)) kind ("os error " ++ (toString code)))

@[nospecialize] def Gen.outside.Stream.end' {α : Type} [Num α] (self : Gen.outside.Stream) : (Except Gen.outside.IoError Unit) :=
  match (Gen.outside.cut (α := α)) self.peer self.sent.bytes with | some code => .error ((Gen.outside.system_error (α := α)) code) | none => .ok ()

@[nospecialize] def Gen.outside.Stream.read_line {α : Type} [Num α] (self : Gen.outside.Stream) (out : String) : (Except Gen.outside.IoError (Int × Gen.outside.Stream × String)) := do
  let mut self := self
  let mut out := out
  let mut line : (Array Int) := #[]
  let (t'1, t'2, t'3) ← Gen.outside.File.read_until (α := α) self.answer (10 : Int) line
  self := ({ self with answer := t'2 } : Gen.outside.Stream)
  line := t'3
  let read := t'1
  if (line.back?) ≠ (some (10 : Int)) then
    let t'4 ← Gen.outside.Stream.end' (α := α) self
  match Rs.fromUtf8 line with
  | .ok text =>
    out := out ++ text
    return (read, self, out)
  | .error _ =>
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.InvalidData "stream did not contain valid UTF-8")

@[nospecialize] def Gen.outside.single_bytes {α : Type} [Num α] (value : α) : (Array Int) := Id.run do
  let bits := Num.toBits value
  let sign := Rs.shr bits (63 : Int)
  let exponent := Int.tmod (Rs.shr bits (52 : Int)) (2048 : Int)
  let fraction := Int.tmod (Rs.shr bits (29 : Int)) (8388608 : Int)
  let mut left := if exponent = (2047 : Int) then (((sign * (2147483648 : Int)) + (2139095040 : Int)) + (if (Int.tmod bits (4503599627370496 : Int)) = (0 : Int) then (0 : Int) else (4194304 : Int))) else (if exponent < (897 : Int) then (sign * (2147483648 : Int)) else (((sign * (2147483648 : Int)) + ((exponent - (896 : Int)) * (8388608 : Int))) + fraction))
  let mut bytes : (Array Int) := #[]
  for _ in Rs.rangeI (0 : Int) (4 : Int) do
    bytes := bytes.push (Rs.wrapU 8 (Int.tmod left (256 : Int)))
    left := Int.tdiv left (256 : Int)
  return bytes

@[nospecialize] def Gen.outside.entries {α : Type} [Num α] (path : String) : (Option (Array String)) :=
  Rs.World.entries path

@[nospecialize] def Gen.outside.extension {α : Type} [Num α] (path : String) : (Option String) := do
  let t'1 ← Rs.fileName path
  let name := t'1
  match Rs.rfind name (Rs.pChar '.') with
  | some 0 | none =>
    none
  | some at' =>
    some (Rs.sliceStr name (at' + (1 : Int)) (Rs.slen name))

@[nospecialize] def Gen.outside.modified {α : Type} [Num α] (path : String) : (Option Int) :=
  Rs.World.modified path

@[nospecialize] def Gen.outside.File.read_at_most {α : Type} [Num α] (self : Gen.outside.File) (len : Int) : ((Array Int) × Gen.outside.File) := Id.run do
  let mut self := self
  let from' := Rs.imin self.at' (Int.ofNat self.bytes.size)
  let to := from' + (Rs.imin len ((Int.ofNat self.bytes.size) - from'))
  self := ({ self with at' := to } : Gen.outside.File)
  return (Rs.slice self.bytes from' to, self)

@[nospecialize] def Gen.outside.Stream.read_exact_len {α : Type} [Num α] (self : Gen.outside.Stream) (len : Int) : (Except Gen.outside.IoError ((Array Int) × Gen.outside.Stream)) := do
  let mut self := self
  let (t'1, t'2) := Gen.outside.File.read_at_most (α := α) self.answer len
  self := ({ self with answer := t'2 } : Gen.outside.Stream)
  let got := t'1
  if (Int.ofNat got.size) < len then
    let t'3 ← Gen.outside.Stream.end' (α := α) self
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.UnexpectedEof "failed to fill whole buffer")
  return (got, self)

@[nospecialize] def Gen.outside.heard {α : Type} [Num α] (peer : String) (sent : (Array Int)) : (Array Int) :=
  Rs.World.heard peer sent

@[nospecialize] def Gen.outside.unsent {α : Type} [Num α] (peer : String) (sent : (Array Int)) : (Option Int) :=
  Rs.World.unsent peer sent

@[nospecialize] def Gen.outside.Stream.write_all {α : Type} [Num α] (self : Gen.outside.Stream) (bytes : (Array Int)) : (Except Gen.outside.IoError Gen.outside.Stream) := do
  let mut self := self
  let t'2 ← Gen.outside.Sink.write_all (α := α) self.sent bytes
  self := ({ self with sent := t'2 } : Gen.outside.Stream)
  match (Gen.outside.unsent (α := α)) self.peer self.sent.bytes with
  | some code =>
    throw ((Gen.outside.system_error (α := α)) code)
  | _ =>
    pure ()
  self := ({ self with answer := ({ self.answer with bytes := self.answer.bytes ++ ((Gen.outside.heard (α := α)) self.peer self.sent.bytes) } : Gen.outside.File) } : Gen.outside.Stream)
  return self

@[nospecialize] def Gen.outside.empty_sink {α : Type} [Num α] : Gen.outside.Sink :=
  ({ bytes := #[], open' := true } : Gen.outside.Sink)

@[nospecialize] def Gen.outside.Stream.open' {α : Type} [Num α] (peer : String) : Gen.outside.Stream :=
  (let bytes := (Gen.outside.heard (α := α)) peer #[]; ({ peer := peer, sent := Gen.outside.empty_sink (α := α), answer := ({ bytes := bytes, at' := (0 : Int) } : Gen.outside.File) } : Gen.outside.Stream))

@[nospecialize] def Gen.outside.callers {α : Type} [Num α] (port : Int) : (Array String) :=
  Rs.World.callers port

@[nospecialize] def Gen.outside.unreached {α : Type} [Num α] (peer : String) : (Option Int) :=
  Rs.World.unreached peer

@[nospecialize] def Gen.outside.listen {α : Type} [Num α] (port : Int) : (Except Gen.outside.IoError (Array Gen.outside.Stream)) :=
  match (Gen.outside.unreached (α := α)) ("127.0.0.1:" ++ (toString port)) with | some code => .error ((Gen.outside.system_error (α := α)) code) | none => .ok (((Gen.outside.callers (α := α)) port).map (Gen.outside.Stream.open' (α := α)))

structure Gen.outside.Clock where
  at' : Int
  readings : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.ticks {α : Type} [Num α] (reading : Int) : Int :=
  (Int.ofNat (Rs.World.ticks reading))

@[nospecialize] def Gen.outside.Clock.read {α : Type} [Num α] (self : Gen.outside.Clock) : (Int × Gen.outside.Clock) := Id.run do
  let mut self := self
  self := ({ self with at' := self.at' + ((Gen.outside.ticks (α := α)) self.readings) } : Gen.outside.Clock)
  self := ({ self with readings := self.readings + (1 : Int) } : Gen.outside.Clock)
  return (self.at', self)

@[nospecialize] def Gen.outside.seconds_of {α : Type} [Num α] (nanoseconds : Int) : α :=
  (Num.ofInt nanoseconds : α) / (1.0e9 : α)

structure Gen.outside.Pipeline where
  shader : String
  entry : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.gpu_reports {α : Type} [Num α] (step : String) (work : Int) : (Int × String) :=
  Rs.World.gpuReports step work

@[nospecialize] def Gen.outside.gpu_waited {α : Type} [Num α] (submission : Int) : (Option String) :=
  Rs.World.gpuWaited submission

@[nospecialize] def Gen.outside.gpu_viewed {α : Type} [Num α] (bytes : (Array Int)) : (Option String) :=
  Rs.World.gpuViewed bytes

@[nospecialize] def Gen.outside.uploaded {α : Type} [Num α] (buffer : (Array Int)) (bytes : (Array Int)) : (Array Int) := Id.run do
  if (Int.ofNat bytes.size) > (Int.ofNat buffer.size) then
    return buffer
  let mut out := bytes
  out := out ++ (Rs.slice buffer (Int.ofNat bytes.size) (Int.ofNat buffer.size))
  return out

@[nospecialize] def Gen.outside.word_bytes {α : Type} [Num α] (words : (Array Int)) : (Array Int) := Id.run do
  let mut bytes : (Array Int) := #[]
  for word in words do
    let mut rest := word
    for _ in Rs.rangeI (0 : Int) (4 : Int) do
      bytes := bytes.push (Rs.wrapU 8 (Int.tmod rest (256 : Int)))
      rest := Int.tdiv rest (256 : Int)
  return bytes

@[nospecialize] def Gen.outside.gpu_mapped {α : Type} [Num α] (bytes : (Array Int)) (mode : String) : (Option String) :=
  Rs.World.gpuMapped bytes mode

@[nospecialize] def Gen.outside.gpu_computed {α : Type} [Num α] (shader : String) (entry : String) (params : (Array Int)) (program : (Array Int)) (input : (Array Int)) (header : (Array Int)) (repeats : Int) : ((Array Int) × (Array Int)) :=
  Rs.World.gpuComputed shader entry params program input header repeats

@[nospecialize] def Gen.outside.gpu_submitted {α : Type} [Num α] (input : (Array Int)) (header : (Array Int)) : (Option Int) :=
  Rs.World.gpuSubmitted input header

@[nospecialize] def Gen.outside.sized {α : Type} [Num α] (bytes : (Array Int)) (size : Int) : (Array Int) := Id.run do
  let mut out := bytes
  out := Rs.slice out 0 size ++ Array.replicate (size.toNat - out.size) (0 : Int)
  return out

@[nospecialize] def Gen.outside.gpu_polled {α : Type} [Num α] (bytes : (Array Int)) : (Option String) :=
  Rs.World.gpuPolled bytes

@[nospecialize] def Gen.outside.gpu_uploads {α : Type} [Num α] (size : Int) : Bool :=
  Rs.World.gpuUploads size

@[nospecialize] def Gen.outside.exponent_form {α : Type} [Num α] (value : α) : String := Id.run do
  let text := Num.disp value
  let (sign, text'1) := match Rs.stripPrefix text (Rs.pChar '-') with | some rest => ("-", rest) | none => ("", text)
  let (whole, part) := match Rs.splitOnce text'1 (Rs.pChar '.') with | some (whole, part) => (whole, part) | none => (text'1, "")
  let point := Rs.wrapI 64 (Rs.slen whole)
  let digits := whole ++ part
  let kept := Rs.trimStartMatches digits (Rs.pChar '0')
  if kept.isEmpty = true then
    return sign ++ "0e0"
  let exponent := (point - (1 : Int)) - ((Rs.wrapI 64 (Rs.slen digits)) - (Rs.wrapI 64 (Rs.slen kept)))
  let kept'2 := Rs.trimEndMatches kept (Rs.pChar '0')
  if (Rs.slen kept'2) = (1 : Int) then
    return sign ++ kept'2 ++ "e" ++ (toString exponent)
  else
    return sign ++ (Rs.sliceStr kept'2 0 (1 : Int)) ++ "." ++ (Rs.sliceStr kept'2 (1 : Int) (Rs.slen kept'2)) ++ "e" ++ (toString exponent)

@[nospecialize] def Gen.outside.cores {α : Type} [Num α] : (Option Int) :=
  Rs.World.cores.map fun others => Int.ofNat others + 1

@[nospecialize] def Gen.outside.gpu_adapter {α : Type} [Num α] (high : Bool) : (Option (String × String × Bool × Bool × Bool)) :=
  Rs.World.gpuAdapter high

@[nospecialize] def Gen.outside.gpu_device {α : Type} [Num α] (doubles : Bool) (mappable : Bool) : (Option (Int × Int)) :=
  Rs.World.gpuDevice doubles mappable

@[nospecialize] def Gen.outside.gpu_reason {α : Type} [Num α] (what : String) : String :=
  Rs.World.gpuReason what

@[nospecialize] def Gen.outside.Stream.start {α : Type} [Num α] (program : String) : (Except Gen.outside.IoError Gen.outside.Stream) :=
  if ((Gen.outside.spawned (α := α)) program #[]) = true then (.ok ((Gen.outside.Stream.open' (α := α)) program)) else (.error ((Gen.outside.system_error (α := α)) (2 : Int)))

@[nospecialize] def Gen.outside.linked_libproj {α : Type} [Num α] : Bool :=
  Rs.World.linkedLibproj

@[nospecialize] def Gen.outside.Clock.started {α : Type} [Num α] : Gen.outside.Clock :=
  ({ at' := (0 : Int), readings := (0 : Int) } : Gen.outside.Clock)

@[nospecialize] def Gen.outside.built_with {α : Type} [Num α] (name : String) : (Option String) :=
  Rs.World.builtWith name

@[nospecialize] def Gen.outside.executable {α : Type} [Num α] : (Option String) :=
  Rs.World.executable

structure Gen.outside.Packet (α : Type) where
  lanes : (Array α)
deriving Inhabited

@[nospecialize] def Gen.outside.Packet.with' {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) (f : (α → α → α)) : (Gen.outside.Packet α) :=
  ({ lanes := (self.lanes.zip other.lanes).map (fun ((a, b) : (α × α)) => f a b) } : (Gen.outside.Packet α))

@[nospecialize] def Gen.outside.Packet.add {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.with' (α := α) self other (fun (a : α) (b : α) => a + b)

@[nospecialize] def Gen.outside.Packet.div {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.with' (α := α) self other (fun (a : α) (b : α) => a / b)

structure Gen.outside.PacketMask where
  lanes : (Array Bool)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.Packet.is_finite {α : Type} [Num α] (self : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  ({ lanes := self.lanes.map (fun (x : α) => decide ((Num.abs x) ≤ (1.7976931348623157e308 : α))) } : Gen.outside.PacketMask)

@[nospecialize] def Gen.outside.Packet.mul {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.with' (α := α) self other (fun (a : α) (b : α) => a * b)

@[nospecialize] def Gen.outside.Packet.each {α : Type} [Num α] (self : (Gen.outside.Packet α)) (f : (α → α)) : (Gen.outside.Packet α) :=
  ({ lanes := self.lanes.map (fun (x : α) => f x) } : (Gen.outside.Packet α))

@[nospecialize] def Gen.outside.Packet.abs {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.each (α := α) self (fun (x : α) => Num.abs x)

@[nospecialize] def Gen.outside.TWO_64 {α : Type} [Num α] : Int :=
  (18446744073709551616 : Int)

@[nospecialize] def Gen.outside.wrapped {α : Type} [Num α] (n : Int) : Int :=
  Int.emod n (Gen.outside.TWO_64 (α := α) : Int)

@[nospecialize] def Gen.outside.Packet.integer_bit_mask {α : Type} [Num α] (self : (Gen.outside.Packet α)) (SHIFT : Int) : Gen.outside.PacketMask :=
  ({ lanes := self.lanes.map (fun (x : α) => decide ((Rs.bitAnd (Rs.shr ((Gen.outside.wrapped (α := α)) (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) x)) ((63 : Int) - SHIFT)) (1 : Int)) = (1 : Int))) } : Gen.outside.PacketMask)

@[nospecialize] def Gen.outside.Packet.test {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) (f : (α → α → Bool)) : Gen.outside.PacketMask :=
  ({ lanes := (self.lanes.zip other.lanes).map (fun ((a, b) : (α × α)) => f a b) } : Gen.outside.PacketMask)

@[nospecialize] def Gen.outside.Packet.lt {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  Gen.outside.Packet.test (α := α) self other (fun (a : α) (b : α) => decide (a < b))

@[nospecialize] def Gen.outside.Packet.mul_add {α : Type} [Num α] (self : (Gen.outside.Packet α)) (a : (Gen.outside.Packet α)) (b : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let product := (self.lanes.zip a.lanes).zip b.lanes; ({ lanes := product.map (fun (((x, y), z) : ((α × α) × α)) => Num.fma x y z) } : (Gen.outside.Packet α)))

@[nospecialize] def Gen.outside.Packet.neg {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.each (α := α) self (fun (a : α) => -a)

@[nospecialize] def Gen.outside.round_even {α : Type} [Num α] (x : α) : α :=
  (let low := Num.floor x; let left := x - low; let near := if left < (0.5 : α) then low else (if left > (0.5 : α) then (low + (1.0 : α)) else (if (Int.tmod (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) low) (2 : Int)) = (0 : Int) then low else (low + (1.0 : α)))); Num.copysign near x)

@[nospecialize] def Gen.outside.Packet.round {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.each (α := α) self (fun (x : α) => (Gen.outside.round_even (α := α)) x)

@[nospecialize] def Gen.outside.Packet.select {α : Type} [Num α] (mask : Gen.outside.PacketMask) (if_true : (Gen.outside.Packet α)) (if_false : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let lanes := (mask.lanes.zip if_true.lanes).zip if_false.lanes; ({ lanes := lanes.map (fun (((m, y), n) : ((Bool × α) × α)) => if m = true then y else n) } : (Gen.outside.Packet α)))

@[nospecialize] def Gen.outside.Packet.splat_like {α : Type} [Num α] (self : (Gen.outside.Packet α)) (value : α) : (Gen.outside.Packet α) :=
  ({ lanes := Array.replicate (Int.toNat (Int.ofNat self.lanes.size)) value } : (Gen.outside.Packet α))

@[nospecialize] def Gen.outside.Packet.sub {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.with' (α := α) self other (fun (a : α) (b : α) => a - b)

@[nospecialize] def Gen.outside.PacketMask.not {α : Type} [Num α] (self : Gen.outside.PacketMask) : Gen.outside.PacketMask :=
  ({ lanes := self.lanes.map (fun (a : Bool) => !a) } : Gen.outside.PacketMask)

@[nospecialize] def Gen.outside.PacketMask.any {α : Type} [Num α] (self : Gen.outside.PacketMask) : Bool :=
  self.lanes.any (fun (a : Bool) => a)

@[nospecialize] def Gen.outside.Packet.reload {α : Type} [Num α] (self : (Gen.outside.Packet α)) (lanes : (Array α)) : (Gen.outside.Packet α) :=
  ({ lanes := lanes } : (Gen.outside.Packet α))

@[nospecialize] def Gen.outside.Packet.to_array {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Array α) :=
  self.lanes

@[nospecialize] def Gen.outside.packed {α : Type} [Num α] (tests : (Array Bool)) : Int := Id.run do
  let mut out := (0 : Int)
  let mut weight := (1 : Int)
  for test in tests do
    if test = true then
      out := out + weight
    weight := weight * (2 : Int)
  return out

@[nospecialize] def Gen.outside.PacketMask.bits {α : Type} [Num α] (self : Gen.outside.PacketMask) : Int :=
  (Gen.outside.packed (α := α)) self.lanes

structure Gen.outside.PacketToken where
  width : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.Packet.splat {α : Type} [Num α] (tok : Gen.outside.PacketToken) (value : α) : (Gen.outside.Packet α) :=
  ({ lanes := Array.replicate (Int.toNat tok.width) value } : (Gen.outside.Packet α))

@[nospecialize] def Gen.outside.Packet.sqrt {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.each (α := α) self (fun (x : α) => Num.sqrt x)

@[nospecialize] def Gen.outside.PacketMask.all {α : Type} [Num α] (self : Gen.outside.PacketMask) : Bool :=
  self.lanes.all (fun (a : Bool) => a)

@[nospecialize] def Gen.outside.PacketMask.and {α : Type} [Num α] (self : Gen.outside.PacketMask) (other : Gen.outside.PacketMask) : Gen.outside.PacketMask :=
  ({ lanes := (self.lanes.zip other.lanes).map (fun ((a, b) : (Bool × Bool)) => a && b) } : Gen.outside.PacketMask)

@[nospecialize] def Gen.outside.Packet.copysign {α : Type} [Num α] (self : (Gen.outside.Packet α)) (sign : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.with' (α := α) self sign (fun (a : α) (b : α) => Num.copysign a b)

@[nospecialize] def Gen.outside.Packet.ge {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  Gen.outside.Packet.test (α := α) self other (fun (a : α) (b : α) => decide (a ≥ b))

@[nospecialize] def Gen.outside.Packet.le {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  Gen.outside.Packet.test (α := α) self other (fun (a : α) (b : α) => decide (a ≤ b))

@[nospecialize] def Gen.outside.Packet.eq {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  Gen.outside.Packet.test (α := α) self other (fun (a : α) (b : α) => decide (Num.eq a b))

@[nospecialize] def Gen.outside.Packet.gt {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  Gen.outside.Packet.test (α := α) self other (fun (a : α) (b : α) => decide (a > b))

@[nospecialize] def Gen.outside.Packet.sign_mask {α : Type} [Num α] (self : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  ({ lanes := self.lanes.map (fun (x : α) => Num.isSignNegative x) } : Gen.outside.PacketMask)

structure Gen.outside.GeoCoord (α : Type) where
  x : α
  y : α
deriving Inhabited

@[nospecialize] def Gen.outside.Row.as_ref {α : Type} [Num α] (self : (Gen.outside.Row α)) : (Gen.outside.Row α) :=
  self

@[nospecialize] def Gen.outside.Connection.open_in_memory {α : Type} [Num α] : (Except Gen.outside.SqlError (Gen.outside.Connection α)) :=
  .ok ((Gen.outside.database (α := α)) ":memory:")

@[nospecialize] def Gen.outside.power_of_two {α : Type} [Num α] (k : α) : α :=
  (Num.ofBits ((Gen.outside.wrapped (α := α)) (Rs.shl (((Gen.outside.wrapped (α := α)) (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) k)) + (1023 : Int)) (52 : Int))) : α)

@[nospecialize] def Gen.outside.Packet.scale_pow2 {α : Type} [Num α] (self : (Gen.outside.Packet α)) (k : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.with' (α := α) self k (fun (x : α) (k'1 : α) => (let half := (Gen.outside.round_even (α := α)) (k'1 * (0.5 : α)); (x * ((Gen.outside.power_of_two (α := α)) half)) * ((Gen.outside.power_of_two (α := α)) (k'1 - half))))

@[nospecialize] def Gen.outside.Packet.split_exponent {α : Type} [Num α] (self : (Gen.outside.Packet α)) : ((Gen.outside.Packet α) × (Gen.outside.Packet α)) :=
  (Gen.outside.Packet.each (α := α) self (fun (x : α) => (Num.ofBits (Rs.bitOr (Rs.bitAnd (Num.toBits x) (4503599627370495 : Int)) (4607182418800017408 : Int)) : α)), Gen.outside.Packet.each (α := α) self (fun (x : α) => (Num.ofInt ((Rs.shr (Num.toBits x) (52 : Int)) - (1023 : Int)) : α)))

@[nospecialize] def Gen.outside.Packet.max' {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.with' (α := α) self other (fun (a : α) (b : α) => if a > b then a else b)

@[nospecialize] def Gen.outside.Packet.min' {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.with' (α := α) self other (fun (a : α) (b : α) => if a < b then a else b)

@[nospecialize] def Gen.outside.Packet.floor {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.each (α := α) self (fun (x : α) => Num.floor x)

@[nospecialize] def Gen.outside.Packet.zero {α : Type} [Num α] (tok : Gen.outside.PacketToken) : (Gen.outside.Packet α) :=
  ({ lanes := Array.replicate (Int.toNat tok.width) (0.0 : α) } : (Gen.outside.Packet α))

@[nospecialize] def Gen.outside.PacketMask.or {α : Type} [Num α] (self : Gen.outside.PacketMask) (other : Gen.outside.PacketMask) : Gen.outside.PacketMask :=
  ({ lanes := (self.lanes.zip other.lanes).map (fun ((a, b) : (Bool × Bool)) => a || b) } : Gen.outside.PacketMask)

@[nospecialize] def Gen.outside.Packet.add_one {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.add (α := α) self (Gen.outside.Packet.splat_like (α := α) self (1.0 : α))

@[nospecialize] def Gen.outside.File.into_sink {α : Type} [Num α] (self : Gen.outside.File) : Gen.outside.Sink :=
  ({ bytes := self.bytes, open' := true } : Gen.outside.Sink)

@[nospecialize] def Gen.outside.nanoseconds {α : Type} [Num α] : Int :=
  Rs.World.nanoseconds

@[nospecialize] def Gen.outside.IoError.kind {α : Type} [Num α] (self : Gen.outside.IoError) : Gen.outside.ErrorKind :=
  self.code

@[nospecialize] def Gen.outside.Stream.read_byte {α : Type} [Num α] (self : Gen.outside.Stream) : (Except Gen.outside.IoError ((Option Int) × Gen.outside.Stream)) := do
  let mut self := self
  let (t'1, t'2) := Gen.outside.File.read_at_most (α := α) self.answer (1 : Int)
  self := ({ self with answer := t'2 } : Gen.outside.Stream)
  let got := t'1
  match Rs.getO got 0 with
  | some byte =>
    return (some byte, self)
  | none =>
    let t'5 ← Gen.outside.Stream.end' (α := α) self
    return (none, self)

@[nospecialize] def Gen.outside.Stream.connect {α : Type} [Num α] (host : String) (port : Int) : (Except Gen.outside.IoError Gen.outside.Stream) :=
  (let peer := host ++ ":" ++ (toString port); match (Gen.outside.unreached (α := α)) peer with | some code => .error ((Gen.outside.system_error (α := α)) code) | none => .ok ((Gen.outside.Stream.open' (α := α)) peer))

@[nospecialize] def Gen.outside.unsecured {α : Type} [Num α] (host : String) (peer : String) : (Option String) :=
  Rs.World.unsecured host peer

@[nospecialize] def Gen.outside.Stream.secure {α : Type} [Num α] (self : Gen.outside.Stream) (host : String) : (Except String Gen.outside.Stream) :=
  (let peer := host ++ " over " ++ self.peer ++ " after " ++ (Rs.fromUtf8Lossy self.sent.bytes); match (Gen.outside.unsecured (α := α)) host peer with | some why => .error why | none => .ok ((Gen.outside.Stream.open' (α := α)) peer))

@[nospecialize] def Gen.outside.Connection.open' {α : Type} [Num α] (path : String) : (Except Gen.outside.SqlError (Gen.outside.Connection α)) := do
  if (¬ (((Gen.outside.is_file (α := α)) path) = true)) ∧ (¬ (((Gen.outside.writable (α := α)) path) = true)) then
    throw (Gen.outside.SqlError.Other "unable to open database file")
  return (Gen.outside.database (α := α)) path

@[nospecialize] def Gen.outside.since_epoch {α : Type} [Num α] : (Except Unit Int) := do
  let seconds := Rs.wrapI 64 (Gen.outside.unix_seconds (α := α))
  if seconds < (0 : Int) then
    throw ()
  return (Rs.wrapU 64 seconds) * (1000 : Int)

structure Gen.outside.CString where
deriving Inhabited, Repr, DecidableEq

inductive Gen.outside.Decoded (α : Type) where
  | U16 (f0 : (Array Int))
  | I16 (f0 : (Array Int))
  | U32 (f0 : (Array Int))
  | I32 (f0 : (Array Int))
  | F32 (f0 : (Array α))
  | F64 (f0 : (Array α))
  | Other
deriving Inhabited

@[nospecialize] def Gen.outside.File.read_exact_len {α : Type} [Num α] (self : Gen.outside.File) (len : Int) : (Except Gen.outside.IoError ((Array Int) × Gen.outside.File)) := do
  let mut self := self
  let from' := self.at'
  if (from' + len) > (Int.ofNat self.bytes.size) then
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.UnexpectedEof "failed to fill whole buffer")
  let out := Rs.slice self.bytes from' (from' + len)
  self := ({ self with at' := self.at' + len } : Gen.outside.File)
  return (out, self)

@[nospecialize] def Gen.outside.GeoCoord.beq {α : Type} [Num α] (a b : (Gen.outside.GeoCoord α)) : Bool :=
  (decide (Num.eq a.x b.x)) && (decide (Num.eq a.y b.y))

@[nospecialize] def Gen.outside.GeoCoord.from_xy {α : Type} [Num α] (x : α) (y : α) : (Gen.outside.GeoCoord α) :=
  ({ x := x, y := y } : (Gen.outside.GeoCoord α))

@[nospecialize] def Gen.outside.GeoCoord.x' {α : Type} [Num α] (self : (Gen.outside.GeoCoord α)) : α :=
  self.x

@[nospecialize] def Gen.outside.GeoCoord.y' {α : Type} [Num α] (self : (Gen.outside.GeoCoord α)) : α :=
  self.y

structure Gen.outside.GeoLine (α : Type) where
  start : (Gen.outside.GeoCoord α)
  end' : (Gen.outside.GeoCoord α)
deriving Inhabited

structure Gen.outside.GeoLineString (α : Type) where
  f0 : (Array (Gen.outside.GeoCoord α))
deriving Inhabited

structure Gen.outside.GeoMultiLineString (α : Type) where
  f0 : (Array (Gen.outside.GeoLineString α))
deriving Inhabited

structure Gen.outside.GeoPoint (α : Type) where
  f0 : (Gen.outside.GeoCoord α)
deriving Inhabited

structure Gen.outside.GeoMultiPoint (α : Type) where
  f0 : (Array (Gen.outside.GeoPoint α))
deriving Inhabited

structure Gen.outside.GeoPolygon (α : Type) where
  exterior : (Gen.outside.GeoLineString α)
  interiors : (Array (Gen.outside.GeoLineString α))
deriving Inhabited

structure Gen.outside.GeoMultiPolygon (α : Type) where
  f0 : (Array (Gen.outside.GeoPolygon α))
deriving Inhabited

structure Gen.outside.GeoRect (α : Type) where
  min' : (Gen.outside.GeoCoord α)
  max' : (Gen.outside.GeoCoord α)
deriving Inhabited

structure Gen.outside.GeoTriangle (α : Type) where
  f0 : (Gen.outside.GeoCoord α)
  f1 : (Gen.outside.GeoCoord α)
  f2 : (Gen.outside.GeoCoord α)
deriving Inhabited

mutual

inductive Gen.outside.GeoGeometry (α : Type) where
  | Point (f0 : (Gen.outside.GeoPoint α))
  | Line (f0 : (Gen.outside.GeoLine α))
  | LineString (f0 : (Gen.outside.GeoLineString α))
  | Polygon (f0 : (Gen.outside.GeoPolygon α))
  | MultiPoint (f0 : (Gen.outside.GeoMultiPoint α))
  | MultiLineString (f0 : (Gen.outside.GeoMultiLineString α))
  | MultiPolygon (f0 : (Gen.outside.GeoMultiPolygon α))
  | GeometryCollection (f0 : (Gen.outside.GeoGeometryCollection α))
  | Rect (f0 : (Gen.outside.GeoRect α))
  | Triangle (f0 : (Gen.outside.GeoTriangle α))

structure Gen.outside.GeoGeometryCollection (α : Type) where
  f0 : (Array (Gen.outside.GeoGeometry α))

end

instance Gen.outside.GeoGeometry.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.outside.GeoGeometry α) := ⟨.Point default⟩
instance Gen.outside.GeoGeometryCollection.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.outside.GeoGeometryCollection α) := ⟨⟨default⟩⟩

@[nospecialize] def Gen.outside.GeoLineString.close {α : Type} [Num α] (self : (Gen.outside.GeoLineString α)) : (Gen.outside.GeoLineString α) := Id.run do
  let mut self := self
  if (match (Rs.getO self.f0 0), (self.f0.back?) with | some x, some y => (Gen.outside.GeoCoord.beq (α := α) x y) | none, none => true | _, _ => false) = false then
    let first := Rs.idx self.f0 (0 : Int)
    self := ({ self with f0 := self.f0.push first } : (Gen.outside.GeoLineString α))
  return self

@[nospecialize] def Gen.outside.GeoRect.max'' {α : Type} [Num α] (self : (Gen.outside.GeoRect α)) : (Gen.outside.GeoCoord α) :=
  self.max'

@[nospecialize] def Gen.outside.GeoRect.min'' {α : Type} [Num α] (self : (Gen.outside.GeoRect α)) : (Gen.outside.GeoCoord α) :=
  self.min'

@[nospecialize] def Gen.outside.GeoRect.new {α : Type} [Num α] (a : (Gen.outside.GeoCoord α)) (b : (Gen.outside.GeoCoord α)) : (Gen.outside.GeoRect α) :=
  (let (low_x, high_x) := if a.x < b.x then (a.x, b.x) else (b.x, a.x); let (low_y, high_y) := if a.y < b.y then (a.y, b.y) else (b.y, a.y); ({ min' := ({ x := low_x, y := low_y } : (Gen.outside.GeoCoord α)), max' := ({ x := high_x, y := high_y } : (Gen.outside.GeoCoord α)) } : (Gen.outside.GeoRect α)))

@[nospecialize] def Gen.outside.GeoTriangle.unchecked_winding {α : Type} [Num α] (a : (Gen.outside.GeoCoord α)) (b : (Gen.outside.GeoCoord α)) (c : (Gen.outside.GeoCoord α)) : (Gen.outside.GeoTriangle α) :=
  Gen.outside.GeoTriangle.mk a b c

@[nospecialize] def Gen.outside.GeoTriangle.v1 {α : Type} [Num α] (self : (Gen.outside.GeoTriangle α)) : (Gen.outside.GeoCoord α) :=
  self.f0

@[nospecialize] def Gen.outside.GeoTriangle.v2 {α : Type} [Num α] (self : (Gen.outside.GeoTriangle α)) : (Gen.outside.GeoCoord α) :=
  self.f1

@[nospecialize] def Gen.outside.GeoTriangle.v3 {α : Type} [Num α] (self : (Gen.outside.GeoTriangle α)) : (Gen.outside.GeoCoord α) :=
  self.f2

@[nospecialize] def Gen.outside.GeoLine.beq {α : Type} [Num α] (a b : (Gen.outside.GeoLine α)) : Bool :=
  (Gen.outside.GeoCoord.beq (α := α) a.start b.start) && (Gen.outside.GeoCoord.beq (α := α) a.end' b.end')

@[nospecialize] def Gen.outside.GeoLineString.beq {α : Type} [Num α] (a b : (Gen.outside.GeoLineString α)) : Bool :=
  (a.f0.size == b.f0.size && (a.f0.zip b.f0).all fun x => (Gen.outside.GeoCoord.beq (α := α) x.1 x.2))

@[nospecialize] def Gen.outside.GeoMultiLineString.beq {α : Type} [Num α] (a b : (Gen.outside.GeoMultiLineString α)) : Bool :=
  (a.f0.size == b.f0.size && (a.f0.zip b.f0).all fun x => (Gen.outside.GeoLineString.beq (α := α) x.1 x.2))

@[nospecialize] def Gen.outside.GeoPoint.beq {α : Type} [Num α] (a b : (Gen.outside.GeoPoint α)) : Bool :=
  (Gen.outside.GeoCoord.beq (α := α) a.f0 b.f0)

@[nospecialize] def Gen.outside.GeoMultiPoint.beq {α : Type} [Num α] (a b : (Gen.outside.GeoMultiPoint α)) : Bool :=
  (a.f0.size == b.f0.size && (a.f0.zip b.f0).all fun x => (Gen.outside.GeoPoint.beq (α := α) x.1 x.2))

@[nospecialize] def Gen.outside.GeoPolygon.beq {α : Type} [Num α] (a b : (Gen.outside.GeoPolygon α)) : Bool :=
  (Gen.outside.GeoLineString.beq (α := α) a.exterior b.exterior) && (a.interiors.size == b.interiors.size && (a.interiors.zip b.interiors).all fun x => (Gen.outside.GeoLineString.beq (α := α) x.1 x.2))

@[nospecialize] def Gen.outside.GeoMultiPolygon.beq {α : Type} [Num α] (a b : (Gen.outside.GeoMultiPolygon α)) : Bool :=
  (a.f0.size == b.f0.size && (a.f0.zip b.f0).all fun x => (Gen.outside.GeoPolygon.beq (α := α) x.1 x.2))

@[nospecialize] def Gen.outside.GeoPoint.x {α : Type} [Num α] (self : (Gen.outside.GeoPoint α)) : α :=
  self.f0.x

@[nospecialize] def Gen.outside.GeoPoint.Coord_x {α : Type} [Num α] (self : (Gen.outside.GeoPoint α)) : α :=
  (Gen.outside.GeoPoint.x (α := α)) self

@[nospecialize] def Gen.outside.GeoPoint.y {α : Type} [Num α] (self : (Gen.outside.GeoPoint α)) : α :=
  self.f0.y

@[nospecialize] def Gen.outside.GeoPoint.Coord_y {α : Type} [Num α] (self : (Gen.outside.GeoPoint α)) : α :=
  (Gen.outside.GeoPoint.y (α := α)) self

@[nospecialize] def Gen.outside.GeoPoint.new {α : Type} [Num α] (x : α) (y : α) : (Gen.outside.GeoPoint α) :=
  Gen.outside.GeoPoint.mk ({ x := x, y := y } : (Gen.outside.GeoCoord α))

@[nospecialize] def Gen.outside.GeoPoint.from_xy {α : Type} [Num α] (x : α) (y : α) : (Gen.outside.GeoPoint α) :=
  (Gen.outside.GeoPoint.new (α := α)) x y

@[nospecialize] def Gen.outside.GeoRect.beq {α : Type} [Num α] (a b : (Gen.outside.GeoRect α)) : Bool :=
  (Gen.outside.GeoCoord.beq (α := α) a.min' b.min') && (Gen.outside.GeoCoord.beq (α := α) a.max' b.max')

@[nospecialize] def Gen.outside.GeoTriangle.beq {α : Type} [Num α] (a b : (Gen.outside.GeoTriangle α)) : Bool :=
  (Gen.outside.GeoCoord.beq (α := α) a.f0 b.f0) && (Gen.outside.GeoCoord.beq (α := α) a.f1 b.f1) && (Gen.outside.GeoCoord.beq (α := α) a.f2 b.f2)

inductive Gen.outside.Lane (α : Type) where
  | Number (f0 : α)
  | Bits (f0 : Int)
deriving Inhabited

@[nospecialize] def Gen.outside.Lane.bits {α : Type} [Num α] (self : (Gen.outside.Lane α)) : Int :=
  match self with | Gen.outside.Lane.Number x => Num.toBits x | Gen.outside.Lane.Bits b => b

structure Gen.outside.Register (α : Type) where
  lanes : (Array (Gen.outside.Lane α))
deriving Inhabited

@[nospecialize] def Gen.outside.Register.with' {α : Type} [Num α] (self : (Gen.outside.Register α)) (other : (Gen.outside.Register α)) (f : ((Gen.outside.Lane α) → (Gen.outside.Lane α) → (Gen.outside.Lane α))) : (Gen.outside.Register α) :=
  ({ lanes := (self.lanes.zip other.lanes).map (fun ((a, b) : ((Gen.outside.Lane α) × (Gen.outside.Lane α))) => f a b) } : (Gen.outside.Register α))

@[nospecialize] def Gen.outside.Instructions.u_mm256_add_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) ((Gen.outside.Lane.bits (α := α) x) + (Gen.outside.Lane.bits (α := α) y))))

@[nospecialize] def Gen.outside.Lane.number {α : Type} [Num α] (self : (Gen.outside.Lane α)) : α :=
  match self with | Gen.outside.Lane.Number x => x | Gen.outside.Lane.Bits b => (Num.ofBits b : α)

@[nospecialize] def Gen.outside.Instructions.u_mm256_add_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) + (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.ONES {α : Type} [Num α] : Int :=
  (18446744073709551615 : Int)

@[nospecialize] def Gen.outside.SIGN {α : Type} [Num α] : Int :=
  (9223372036854775808 : Int)

@[nospecialize] def Gen.outside.Lane.masked {α : Type} [Num α] (mask : Int) (x : α) : (Gen.outside.Lane α) :=
  if mask = (Gen.outside.SIGN (α := α) : Int) then (Gen.outside.Lane.Bits (if (Num.isSignNegative x) = true then (Gen.outside.SIGN (α := α) : Int) else (0 : Int))) else (if mask = (Gen.outside.ONES (α := α) : Int) then (Gen.outside.Lane.Number x) else (Gen.outside.Lane.Bits (Rs.bitAnd mask (Num.toBits x))))

@[nospecialize] def Gen.outside.Lane.and {α : Type} [Num α] (self : (Gen.outside.Lane α)) (other : (Gen.outside.Lane α)) : (Gen.outside.Lane α) :=
  match (self, other) with | (Gen.outside.Lane.Bits m, Gen.outside.Lane.Number x) => (Gen.outside.Lane.masked (α := α)) m x | (Gen.outside.Lane.Number x, Gen.outside.Lane.Bits m) => (Gen.outside.Lane.masked (α := α)) m x | (a, b) => Gen.outside.Lane.Bits (Rs.bitAnd (Gen.outside.Lane.bits (α := α) a) (Gen.outside.Lane.bits (α := α) b))

@[nospecialize] def Gen.outside.Instructions.u_mm256_and_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.and (α := α) x y)

@[nospecialize] def Gen.outside.Instructions.u_mm256_and_si256 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.bitAnd (Gen.outside.Lane.bits (α := α) x) (Gen.outside.Lane.bits (α := α) y)))

@[nospecialize] def Gen.outside.Lane.andnot {α : Type} [Num α] (self : (Gen.outside.Lane α)) (other : (Gen.outside.Lane α)) : (Gen.outside.Lane α) :=
  match (self, other) with | (Gen.outside.Lane.Bits m, Gen.outside.Lane.Number x) => (if m = (Gen.outside.SIGN (α := α) : Int) then (Gen.outside.Lane.Number (Num.abs x)) else (Gen.outside.Lane.Bits (Rs.bitAnd ((Gen.outside.ONES (α := α) : Int) - m) (Num.toBits x)))) | (a, b) => Gen.outside.Lane.Bits (Rs.bitAnd ((Gen.outside.ONES (α := α) : Int) - (Gen.outside.Lane.bits (α := α) a)) (Gen.outside.Lane.bits (α := α) b))

@[nospecialize] def Gen.outside.Instructions.u_mm256_andnot_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.andnot (α := α) x y)

@[nospecialize] def Gen.outside.Lane.high {α : Type} [Num α] (self : (Gen.outside.Lane α)) : Bool :=
  match self with | Gen.outside.Lane.Number x => Num.isSignNegative x | Gen.outside.Lane.Bits b => decide (b ≥ (Gen.outside.SIGN (α := α) : Int))

@[nospecialize] def Gen.outside.Instructions.u_mm256_blendv_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (no : (Gen.outside.Register α)) (yes : (Gen.outside.Register α)) (mask : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  (let lanes := (no.lanes.zip yes.lanes).zip mask.lanes; ({ lanes := lanes.map (fun (((n, y), m) : (((Gen.outside.Lane α) × (Gen.outside.Lane α)) × (Gen.outside.Lane α))) => if (Gen.outside.Lane.high (α := α) m) = true then y else n) } : (Gen.outside.Register α)))

@[nospecialize] def Gen.outside.Instructions.u_mm256_castpd_si256 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  a

@[nospecialize] def Gen.outside.Instructions.u_mm256_castsi256_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  a

@[nospecialize] def Gen.outside.Lane.of_test {α : Type} [Num α] (test : Bool) : (Gen.outside.Lane α) :=
  Gen.outside.Lane.Bits (if test = true then (Gen.outside.ONES (α := α) : Int) else (0 : Int))

@[nospecialize] def Gen.outside.compares {α : Type} [Num α] (predicate : Int) (a : α) (b : α) : Bool :=
  if predicate = (0 : Int) then (decide (Num.eq a b)) else (if predicate = (17 : Int) then (decide (a < b)) else (if predicate = (18 : Int) then (decide (a ≤ b)) else (if predicate = (29 : Int) then (decide (a ≥ b)) else (if predicate = (30 : Int) then (decide (a > b)) else true))))

@[nospecialize] def Gen.outside.Register.compared {α : Type} [Num α] (self : (Gen.outside.Register α)) (predicate : Int) (other : (Gen.outside.Register α)) : (Array Bool) :=
  (self.lanes.zip other.lanes).map (fun ((a, b) : ((Gen.outside.Lane α) × (Gen.outside.Lane α))) => (Gen.outside.compares (α := α)) predicate (Gen.outside.Lane.number (α := α) a) (Gen.outside.Lane.number (α := α) b))

@[nospecialize] def Gen.outside.Instructions.u_mm256_cmp_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) (PREDICATE : Int) : (Gen.outside.Register α) :=
  ({ lanes := (Gen.outside.Register.compared (α := α) a PREDICATE b).map (fun (t : Bool) => (Gen.outside.Lane.of_test (α := α)) t) } : (Gen.outside.Register α))

@[nospecialize] def Gen.outside.Instructions.u_mm256_div_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) / (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Register.each {α : Type} [Num α] (self : (Gen.outside.Register α)) (f : ((Gen.outside.Lane α) → (Gen.outside.Lane α))) : (Gen.outside.Register α) :=
  ({ lanes := self.lanes.map (fun (l : (Gen.outside.Lane α)) => f l) } : (Gen.outside.Register α))

@[nospecialize] def Gen.outside.Instructions.u_mm256_floor_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (Num.floor (Gen.outside.Lane.number (α := α) x)))

@[nospecialize] def Gen.outside.Instructions.u_mm256_fmadd_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) (c : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  (let product := (a.lanes.zip b.lanes).zip c.lanes; ({ lanes := product.map (fun (((x, y), z) : (((Gen.outside.Lane α) × (Gen.outside.Lane α)) × (Gen.outside.Lane α))) => Gen.outside.Lane.Number (Num.fma (Gen.outside.Lane.number (α := α) x) (Gen.outside.Lane.number (α := α) y) (Gen.outside.Lane.number (α := α) z))) } : (Gen.outside.Register α)))

@[nospecialize] def Gen.outside.Instructions.u_mm256_max_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => if (Gen.outside.Lane.number (α := α) x) > (Gen.outside.Lane.number (α := α) y) then x else y)

@[nospecialize] def Gen.outside.Instructions.u_mm256_min_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => if (Gen.outside.Lane.number (α := α) x) < (Gen.outside.Lane.number (α := α) y) then x else y)

@[nospecialize] def Gen.outside.Instructions.u_mm256_movemask_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : Int :=
  (let tests := a.lanes.map (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.high (α := α) x); (Gen.outside.packed (α := α)) tests)

@[nospecialize] def Gen.outside.Instructions.u_mm256_mul_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) * (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Lane.joined {α : Type} [Num α] (mask : Int) (x : α) : (Gen.outside.Lane α) :=
  if mask = (0 : Int) then (Gen.outside.Lane.Number x) else (if mask = (Gen.outside.SIGN (α := α) : Int) then (Gen.outside.Lane.Number (-(Num.abs x))) else (Gen.outside.Lane.Bits (Rs.bitOr mask (Num.toBits x))))

@[nospecialize] def Gen.outside.Lane.or {α : Type} [Num α] (self : (Gen.outside.Lane α)) (other : (Gen.outside.Lane α)) : (Gen.outside.Lane α) :=
  match (self, other) with | (Gen.outside.Lane.Bits m, Gen.outside.Lane.Number x) => (Gen.outside.Lane.joined (α := α)) m x | (Gen.outside.Lane.Number x, Gen.outside.Lane.Bits m) => (Gen.outside.Lane.joined (α := α)) m x | (a, b) => Gen.outside.Lane.Bits (Rs.bitOr (Gen.outside.Lane.bits (α := α) a) (Gen.outside.Lane.bits (α := α) b))

@[nospecialize] def Gen.outside.Instructions.u_mm256_or_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.or (α := α) x y)

@[nospecialize] def Gen.outside.Instructions.u_mm256_or_si256 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.bitOr (Gen.outside.Lane.bits (α := α) x) (Gen.outside.Lane.bits (α := α) y)))

@[nospecialize] def Gen.outside.rounded {α : Type} [Num α] (mode : Int) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  if (Int.tmod mode (8 : Int)) = (1 : Int) then (Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (Num.floor (Gen.outside.Lane.number (α := α) x)))) else (Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.round_even (α := α)) (Gen.outside.Lane.number (α := α) x))))

@[nospecialize] def Gen.outside.Instructions.u_mm256_round_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (MODE : Int) : (Gen.outside.Register α) :=
  (Gen.outside.rounded (α := α)) MODE a

@[nospecialize] def Gen.outside.Register.filled {α : Type} [Num α] (n : Int) (lane : (Gen.outside.Lane α)) : (Gen.outside.Register α) :=
  ({ lanes := Array.replicate (Int.toNat n) lane } : (Gen.outside.Register α))

@[nospecialize] def Gen.outside.Instructions.u_mm256_set1_epi64x {α : Type} [Num α] (self : Gen.outside.Instructions) (v : Int) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (4 : Int) (Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) v))

@[nospecialize] def Gen.outside.Instructions.u_mm256_set1_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (v : α) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (4 : Int) (Gen.outside.Lane.Number v)

@[nospecialize] def Gen.outside.Instructions.u_mm256_setzero_pd {α : Type} [Num α] (self : Gen.outside.Instructions) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (4 : Int) (Gen.outside.Lane.Number (0.0 : α))

@[nospecialize] def Gen.outside.shifted_left {α : Type} [Num α] (shift : Int) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) (Rs.shl (Gen.outside.Lane.bits (α := α) x) shift)))

@[nospecialize] def Gen.outside.Instructions.u_mm256_slli_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (SHIFT : Int) : (Gen.outside.Register α) :=
  (Gen.outside.shifted_left (α := α)) SHIFT a

@[nospecialize] def Gen.outside.Instructions.u_mm256_sqrt_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (Num.sqrt (Gen.outside.Lane.number (α := α) x)))

@[nospecialize] def Gen.outside.Instructions.u_mm256_srli_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (SHIFT : Int) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.shr (Gen.outside.Lane.bits (α := α) x) SHIFT))

@[nospecialize] def Gen.outside.Instructions.u_mm256_sub_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) ((Gen.outside.Lane.bits (α := α) x) - (Gen.outside.Lane.bits (α := α) y))))

@[nospecialize] def Gen.outside.Instructions.u_mm256_sub_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) - (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Lane.flipped {α : Type} [Num α] (mask : Int) (x : α) : (Gen.outside.Lane α) :=
  if mask = (Gen.outside.SIGN (α := α) : Int) then (Gen.outside.Lane.Number (-x)) else (Gen.outside.Lane.Bits (Rs.bitXor mask (Num.toBits x)))

@[nospecialize] def Gen.outside.Lane.xor {α : Type} [Num α] (self : (Gen.outside.Lane α)) (other : (Gen.outside.Lane α)) : (Gen.outside.Lane α) :=
  match (self, other) with | (Gen.outside.Lane.Bits m, Gen.outside.Lane.Number x) => (Gen.outside.Lane.flipped (α := α)) m x | (Gen.outside.Lane.Number x, Gen.outside.Lane.Bits m) => (Gen.outside.Lane.flipped (α := α)) m x | (a, b) => Gen.outside.Lane.Bits (Rs.bitXor (Gen.outside.Lane.bits (α := α) a) (Gen.outside.Lane.bits (α := α) b))

@[nospecialize] def Gen.outside.Instructions.u_mm256_xor_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.xor (α := α) x y)

@[nospecialize] def Gen.outside.Instructions.u_mm512_add_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) ((Gen.outside.Lane.bits (α := α) x) + (Gen.outside.Lane.bits (α := α) y))))

@[nospecialize] def Gen.outside.Instructions.u_mm512_add_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) + (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.u_mm512_and_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.and (α := α) x y)

@[nospecialize] def Gen.outside.Instructions.u_mm512_and_si512 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.bitAnd (Gen.outside.Lane.bits (α := α) x) (Gen.outside.Lane.bits (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.u_mm512_andnot_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.andnot (α := α) x y)

@[nospecialize] def Gen.outside.Instructions.u_mm512_castpd_si512 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  a

@[nospecialize] def Gen.outside.Instructions.u_mm512_castsi512_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  a

@[nospecialize] def Gen.outside.Instructions.u_mm512_cmp_pd_mask {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) (PREDICATE : Int) : Int :=
  (Gen.outside.packed (α := α)) (Gen.outside.Register.compared (α := α) a PREDICATE b)

@[nospecialize] def Gen.outside.Instructions.u_mm512_div_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) / (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.u_mm512_fmadd_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) (c : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  (let product := (a.lanes.zip b.lanes).zip c.lanes; ({ lanes := product.map (fun (((x, y), z) : (((Gen.outside.Lane α) × (Gen.outside.Lane α)) × (Gen.outside.Lane α))) => Gen.outside.Lane.Number (Num.fma (Gen.outside.Lane.number (α := α) x) (Gen.outside.Lane.number (α := α) y) (Gen.outside.Lane.number (α := α) z))) } : (Gen.outside.Register α)))

@[nospecialize] def Gen.outside.Instructions.u_mm512_mask_blend_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (mask : Int) (no : (Gen.outside.Register α)) (yes : (Gen.outside.Register α)) : (Gen.outside.Register α) := Id.run do
  let mut lanes : (Array (Gen.outside.Lane α)) := #[]
  for (index, lane) in no.lanes.mapIdx fun k x => ((k : Int), x) do
    lanes := lanes.push (if (Rs.bitAnd (Rs.shr mask index) (1 : Int)) = (1 : Int) then (Rs.idx yes.lanes index) else lane)
  return ({ lanes := lanes } : (Gen.outside.Register α))

@[nospecialize] def Gen.outside.Instructions.u_mm512_max_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => if (Gen.outside.Lane.number (α := α) x) > (Gen.outside.Lane.number (α := α) y) then x else y)

@[nospecialize] def Gen.outside.Instructions.u_mm512_min_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => if (Gen.outside.Lane.number (α := α) x) < (Gen.outside.Lane.number (α := α) y) then x else y)

@[nospecialize] def Gen.outside.Instructions.u_mm512_movepi64_mask {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : Int :=
  (let tests := a.lanes.map (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.high (α := α) x); (Gen.outside.packed (α := α)) tests)

@[nospecialize] def Gen.outside.Instructions.u_mm512_mul_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) * (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.u_mm512_or_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.or (α := α) x y)

@[nospecialize] def Gen.outside.Instructions.u_mm512_or_si512 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.bitOr (Gen.outside.Lane.bits (α := α) x) (Gen.outside.Lane.bits (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.u_mm512_roundscale_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (MODE : Int) : (Gen.outside.Register α) :=
  (Gen.outside.rounded (α := α)) MODE a

@[nospecialize] def Gen.outside.Instructions.u_mm512_set1_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (v : Int) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (8 : Int) (Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) v))

@[nospecialize] def Gen.outside.Instructions.u_mm512_set1_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (v : α) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (8 : Int) (Gen.outside.Lane.Number v)

@[nospecialize] def Gen.outside.Instructions.u_mm512_setzero_pd {α : Type} [Num α] (self : Gen.outside.Instructions) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (8 : Int) (Gen.outside.Lane.Number (0.0 : α))

@[nospecialize] def Gen.outside.Instructions.u_mm512_sll_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (count : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  (Gen.outside.shifted_left (α := α)) (Gen.outside.Lane.bits (α := α) (Rs.idx count.lanes (0 : Int))) a

@[nospecialize] def Gen.outside.Instructions.u_mm512_slli_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (SHIFT : Int) : (Gen.outside.Register α) :=
  (Gen.outside.shifted_left (α := α)) SHIFT a

@[nospecialize] def Gen.outside.Instructions.u_mm512_sqrt_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (Num.sqrt (Gen.outside.Lane.number (α := α) x)))

@[nospecialize] def Gen.outside.Instructions.u_mm512_srli_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (SHIFT : Int) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.shr (Gen.outside.Lane.bits (α := α) x) SHIFT))

@[nospecialize] def Gen.outside.Instructions.u_mm512_sub_epi64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) ((Gen.outside.Lane.bits (α := α) x) - (Gen.outside.Lane.bits (α := α) y))))

@[nospecialize] def Gen.outside.Instructions.u_mm512_sub_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) - (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.u_mm512_xor_pd {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.xor (α := α) x y)

@[nospecialize] def Gen.outside.Instructions.u_mm_set1_epi64x {α : Type} [Num α] (self : Gen.outside.Instructions) (v : Int) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (2 : Int) (Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) v))

@[nospecialize] def Gen.outside.Instructions.vabsq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (Num.abs (Gen.outside.Lane.number (α := α) x)))

@[nospecialize] def Gen.outside.Instructions.vaddq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) + (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.vaddq_s64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) ((Gen.outside.Lane.bits (α := α) x) + (Gen.outside.Lane.bits (α := α) y))))

@[nospecialize] def Gen.outside.Instructions.vandq_u64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.bitAnd (Gen.outside.Lane.bits (α := α) x) (Gen.outside.Lane.bits (α := α) y)))

@[nospecialize] def Gen.outside.Lane.choose {α : Type} [Num α] (self : (Gen.outside.Lane α)) (yes : (Gen.outside.Lane α)) (no : (Gen.outside.Lane α)) : (Gen.outside.Lane α) :=
  (let mask := Gen.outside.Lane.bits (α := α) self; if mask = (Gen.outside.ONES (α := α) : Int) then yes else (if mask = (0 : Int) then no else (if mask = (Gen.outside.SIGN (α := α) : Int) then (Gen.outside.Lane.Number (Num.copysign (Gen.outside.Lane.number (α := α) no) (Gen.outside.Lane.number (α := α) yes))) else (Gen.outside.Lane.Bits (Rs.bitOr (Rs.bitAnd mask (Gen.outside.Lane.bits (α := α) yes)) (Rs.bitAnd ((Gen.outside.ONES (α := α) : Int) - mask) (Gen.outside.Lane.bits (α := α) no)))))))

@[nospecialize] def Gen.outside.Instructions.vbslq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (mask : (Gen.outside.Register α)) (yes : (Gen.outside.Register α)) (no : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  (let lanes := (mask.lanes.zip yes.lanes).zip no.lanes; ({ lanes := lanes.map (fun (((m, y), n) : (((Gen.outside.Lane α) × (Gen.outside.Lane α)) × (Gen.outside.Lane α))) => Gen.outside.Lane.choose (α := α) m y n) } : (Gen.outside.Register α)))

@[nospecialize] def Gen.outside.Instructions.vceqq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => (Gen.outside.Lane.of_test (α := α)) (decide (Num.eq (Gen.outside.Lane.number (α := α) x) (Gen.outside.Lane.number (α := α) y))))

@[nospecialize] def Gen.outside.Instructions.vcgeq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => (Gen.outside.Lane.of_test (α := α)) (decide ((Gen.outside.Lane.number (α := α) x) ≥ (Gen.outside.Lane.number (α := α) y))))

@[nospecialize] def Gen.outside.Instructions.vcgtq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => (Gen.outside.Lane.of_test (α := α)) (decide ((Gen.outside.Lane.number (α := α) x) > (Gen.outside.Lane.number (α := α) y))))

@[nospecialize] def Gen.outside.Instructions.vcleq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => (Gen.outside.Lane.of_test (α := α)) (decide ((Gen.outside.Lane.number (α := α) x) ≤ (Gen.outside.Lane.number (α := α) y))))

@[nospecialize] def Gen.outside.Instructions.vcltq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => (Gen.outside.Lane.of_test (α := α)) (decide ((Gen.outside.Lane.number (α := α) x) < (Gen.outside.Lane.number (α := α) y))))

@[nospecialize] def Gen.outside.signed {α : Type} [Num α] (bits : Int) : Int :=
  if bits ≥ (Gen.outside.SIGN (α := α) : Int) then (bits - (Gen.outside.TWO_64 (α := α) : Int)) else bits

@[nospecialize] def Gen.outside.Instructions.vcltq_s64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => (Gen.outside.Lane.of_test (α := α)) (if (Gen.outside.Lane.bits (α := α) y) = (0 : Int) then (Gen.outside.Lane.high (α := α) x) else (decide (((Gen.outside.signed (α := α)) (Gen.outside.Lane.bits (α := α) x)) < ((Gen.outside.signed (α := α)) (Gen.outside.Lane.bits (α := α) y))))))

@[nospecialize] def Gen.outside.Instructions.vcvtq_f64_s64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (Num.ofInt ((Gen.outside.signed (α := α)) (Gen.outside.Lane.bits (α := α) x)) : α))

@[nospecialize] def Gen.outside.Instructions.vcvtq_s64_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (Gen.outside.Lane.number (α := α) x))))

@[nospecialize] def Gen.outside.Instructions.vdivq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) / (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.vdupq_n_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (v : α) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (2 : Int) (Gen.outside.Lane.Number v)

@[nospecialize] def Gen.outside.Instructions.vdupq_n_s64 {α : Type} [Num α] (self : Gen.outside.Instructions) (v : Int) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (2 : Int) (Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) v))

@[nospecialize] def Gen.outside.Instructions.vdupq_n_u64 {α : Type} [Num α] (self : Gen.outside.Instructions) (v : Int) : (Gen.outside.Register α) :=
  (Gen.outside.Register.filled (α := α)) (2 : Int) (Gen.outside.Lane.Bits v)

@[nospecialize] def Gen.outside.Instructions.veorq_u64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.bitXor (Gen.outside.Lane.bits (α := α) x) (Gen.outside.Lane.bits (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.vfmaq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) (c : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  (let product := (b.lanes.zip c.lanes).zip a.lanes; ({ lanes := product.map (fun (((x, y), z) : (((Gen.outside.Lane α) × (Gen.outside.Lane α)) × (Gen.outside.Lane α))) => Gen.outside.Lane.Number (Num.fma (Gen.outside.Lane.number (α := α) x) (Gen.outside.Lane.number (α := α) y) (Gen.outside.Lane.number (α := α) z))) } : (Gen.outside.Register α)))

@[nospecialize] def Gen.outside.Instructions.vgetq_lane_u64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (LANE : Int) : Int :=
  Gen.outside.Lane.bits (α := α) (Rs.idx a.lanes (Rs.wrapU 64 LANE))

@[nospecialize] def Gen.outside.Instructions.vmulq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) * (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.vnegq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (-(Gen.outside.Lane.number (α := α) x)))

@[nospecialize] def Gen.outside.Instructions.vorrq_u64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.bitOr (Gen.outside.Lane.bits (α := α) x) (Gen.outside.Lane.bits (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.vrndmq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (Num.floor (Gen.outside.Lane.number (α := α) x)))

@[nospecialize] def Gen.outside.Instructions.vrndnq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.round_even (α := α)) (Gen.outside.Lane.number (α := α) x)))

@[nospecialize] def Gen.outside.Instructions.vshlq_n_s64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (SHIFT : Int) : (Gen.outside.Register α) :=
  (Gen.outside.shifted_left (α := α)) SHIFT a

@[nospecialize] def Gen.outside.Instructions.vshrq_n_s64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (SHIFT : Int) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) (Rs.shr ((Gen.outside.signed (α := α)) (Gen.outside.Lane.bits (α := α) x)) SHIFT)))

@[nospecialize] def Gen.outside.Instructions.vshrq_n_u64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (SHIFT : Int) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits (Rs.shr (Gen.outside.Lane.bits (α := α) x) SHIFT))

@[nospecialize] def Gen.outside.Instructions.vsqrtq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.each (α := α) a (fun (x : (Gen.outside.Lane α)) => Gen.outside.Lane.Number (Num.sqrt (Gen.outside.Lane.number (α := α) x)))

@[nospecialize] def Gen.outside.Instructions.vsubq_f64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Number ((Gen.outside.Lane.number (α := α) x) - (Gen.outside.Lane.number (α := α) y)))

@[nospecialize] def Gen.outside.Instructions.vsubq_s64 {α : Type} [Num α] (self : Gen.outside.Instructions) (a : (Gen.outside.Register α)) (b : (Gen.outside.Register α)) : (Gen.outside.Register α) :=
  Gen.outside.Register.with' (α := α) a b (fun (x : (Gen.outside.Lane α)) (y : (Gen.outside.Lane α)) => Gen.outside.Lane.Bits ((Gen.outside.wrapped (α := α)) ((Gen.outside.Lane.bits (α := α) x) - (Gen.outside.Lane.bits (α := α) y))))

structure Gen.outside.OpenFlags where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.OpenFlags.SQLITE_OPEN_CREATE {α : Type} [Num α] : Int :=
  (4 : Int)

@[nospecialize] def Gen.outside.Packet.load {α : Type} [Num α] (tok : Gen.outside.PacketToken) (lanes : (Array α)) : (Gen.outside.Packet α) :=
  ({ lanes := lanes } : (Gen.outside.Packet α))

@[nospecialize] def Gen.outside.Packet.store {α : Type} [Num α] (self : (Gen.outside.Packet α)) (lanes : (Array α)) : (Array α) := Id.run do
  let mut lanes := lanes
  lanes := self.lanes
  return lanes

@[nospecialize] def Gen.outside.Packet.width {α : Type} [Num α] (self : (Gen.outside.Packet α)) : Int :=
  Int.ofNat self.lanes.size

@[nospecialize] def Gen.outside.PacketToken.vectorize {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : Gen.outside.PacketToken) (f : (Unit → T')) : T' :=
  f ()

@[nospecialize] def Gen.outside.Register.numbers {α : Type} [Num α] (self : (Gen.outside.Register α)) : (Array α) :=
  self.lanes.map (fun (l : (Gen.outside.Lane α)) => Gen.outside.Lane.number (α := α) l)

@[nospecialize] def Gen.outside.Register.of {α : Type} [Num α] (values : (Array α)) : (Gen.outside.Register α) :=
  ({ lanes := values.map (fun (x : α) => Gen.outside.Lane.Number x) } : (Gen.outside.Register α))

@[nospecialize] def Gen.outside.Row.get_bytes_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option (Array Int))) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Blob value =>
    return some value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.Statement.exists' {α : Type} [Num α] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) : (Except Gen.outside.SqlError Bool) := do
  let t'1 ← self.base.ask self.sql params
  let left := t'1
  return !left.isEmpty

@[nospecialize] def Gen.outside.Utf8Error.fmt {α : Type} [Num α] (self : Gen.outside.Utf8Error) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ self.text
  .ok ()
  return f

@[nospecialize] def Gen.outside.V3.vectorize {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : Gen.outside.V3) (f : (Unit → T')) : T' :=
  f ()

@[nospecialize] def Gen.outside.V4.vectorize {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : Gen.outside.V4) (f : (Unit → T')) : T' :=
  f ()

@[nospecialize] def Gen.outside.Value.beq.once {α : Type} [Num α] (rec' : ∀ (a b : (Gen.outside.Value α)), Bool) (a b : (Gen.outside.Value α)) : Bool :=
  match a, b with
  | .Unsigned x0, .Unsigned y0 => (decide (x0 = y0))
  | .Double x0, .Double y0 => (decide (Num.eq x0 y0))
  | .Ascii x0, .Ascii y0 => (decide (x0 = y0))
  | .List x0, .List y0 => (x0.size == y0.size && (x0.zip y0).all fun x => (rec' x.1 x.2))
  | _, _ => false

@[nospecialize] def Gen.outside.Value.beq.deep {α : Type} [Num α] (n : Nat) : ∀ (a b : (Gen.outside.Value α)), Bool :=
  match n with
  | 0 => fun a b => default
  | n + 1 => fun a b => Gen.outside.Value.beq.once (α := α) (Gen.outside.Value.beq.deep (α := α) n) a b

@[nospecialize] def Gen.outside.Value.beq {α : Type} [Num α] (a b : (Gen.outside.Value α)) : Bool :=
  Gen.outside.Value.beq.once (α := α) (Gen.outside.Value.beq.deep (α := α) Rs.loopFuel) a b

@[nospecialize] def Gen.outside.ValueRef.beq {α : Type} [Num α] (a b : (Gen.outside.ValueRef α)) : Bool :=
  match a, b with
  | .Null , .Null  => true
  | .Integer x0, .Integer y0 => (decide (x0 = y0))
  | .Real x0, .Real y0 => (decide (Num.eq x0 y0))
  | .Text x0, .Text y0 => (decide (x0 = y0))
  | .Blob x0, .Blob y0 => (decide (x0 = y0))
  | _, _ => false

@[nospecialize] def Gen.outside.u_CMP_EQ_OQ {α : Type} [Num α] : Int :=
  (0 : Int)

@[nospecialize] def Gen.outside.u_CMP_GE_OQ {α : Type} [Num α] : Int :=
  (29 : Int)

@[nospecialize] def Gen.outside.u_CMP_GT_OQ {α : Type} [Num α] : Int :=
  (30 : Int)

@[nospecialize] def Gen.outside.u_CMP_LE_OQ {α : Type} [Num α] : Int :=
  (18 : Int)

@[nospecialize] def Gen.outside.u_CMP_LT_OQ {α : Type} [Num α] : Int :=
  (17 : Int)

@[nospecialize] def Gen.outside.u_CMP_TRUE_UQ {α : Type} [Num α] : Int :=
  (15 : Int)

@[nospecialize] def Gen.outside.u_MM_FROUND_NO_EXC {α : Type} [Num α] : Int :=
  (8 : Int)

@[nospecialize] def Gen.outside.u_MM_FROUND_TO_NEAREST_INT {α : Type} [Num α] : Int :=
  (0 : Int)

@[nospecialize] def Gen.outside.u_MM_FROUND_TO_NEG_INF {α : Type} [Num α] : Int :=
  (1 : Int)

end ProjModel
