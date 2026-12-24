-- Written by formal/extract from formal/extract/model/outside.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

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
  | Other (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.outside.Connection (α : Type) where
  ask : (String → (Array (Gen.outside.ValueRef α)) → (Except Gen.outside.SqlError (Array (Gen.outside.Row α))))
deriving Inhabited

def Gen.outside.SqlError.to_string {α : Type} [Num α] (self : Gen.outside.SqlError) : String :=
  match self with | Gen.outside.SqlError.QueryReturnedNoRows => "Query returned no rows" | Gen.outside.SqlError.InvalidQuery => "Query is not read-only" | Gen.outside.SqlError.InvalidColumnType index name _ => "Invalid column type at index: " ++ (toString index) ++ ", name: " ++ name | Gen.outside.SqlError.ToSqlConversionFailure _ => "conversion" | Gen.outside.SqlError.Other text => text

def Gen.outside.cell_of {α : Type} [Num α] (text : String) : (Gen.outside.ValueRef α) := Id.run do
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

def Gen.outside.key_of {α : Type} [Num α] (value : (Gen.outside.ValueRef α)) : String :=
  match value with | Gen.outside.ValueRef.Null => "n" | Gen.outside.ValueRef.Integer n => "i" ++ (toString n) | Gen.outside.ValueRef.Real x => "r{}" | Gen.outside.ValueRef.Text bytes => "t" ++ (Rs.fromUtf8Lossy bytes) | Gen.outside.ValueRef.Blob _ => "b"

def Gen.outside.recorded {α : Type} [Num α] (sql : String) (params : (Array (Gen.outside.ValueRef α))) : (Option (Array (Array String))) :=
  Rs.World.answer sql (params.map (Gen.outside.key_of (α := α)))

def Gen.outside.embedded {α : Type} [Num α] : (Gen.outside.Connection α) :=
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

structure Gen.outside.IoError where
  code : Gen.outside.ErrorKind
  text : String
deriving Inhabited, Repr, DecidableEq

def Gen.outside.Row.get_ref {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Gen.outside.ValueRef α)) :=
  Rs.okOr (Rs.getO self.cells index) Gen.outside.SqlError.InvalidQuery

structure Gen.outside.Statement (α : Type) where
  base : (Gen.outside.Connection α)
  sql : String
deriving Inhabited

def Gen.outside.Connection.prepare {α : Type} [Num α] (self : (Gen.outside.Connection α)) (sql : String) : (Except Gen.outside.SqlError (Gen.outside.Statement α)) :=
  .ok ({ base := self, sql := sql } : (Gen.outside.Statement α))

def Gen.outside.Row.column_count {α : Type} [Num α] (self : (Gen.outside.Row α)) : Int :=
  Int.ofNat self.cells.size

structure Gen.outside.Rows (α : Type) where
  left : (Array (Gen.outside.Row α))
deriving Inhabited

def Gen.outside.Rows.next {α : Type} [Num α] (self : (Gen.outside.Rows α)) : (Except Gen.outside.SqlError ((Option (Gen.outside.Row α)) × (Gen.outside.Rows α))) := do
  let mut self := self
  let first := Rs.getO self.left 0
  self := ({ self with left := Rs.slice self.left (1 : Int) (Int.ofNat self.left.size) } : (Gen.outside.Rows α))
  return (first, self)

def Gen.outside.Statement.query {α : Type} [Num α] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) : (Except Gen.outside.SqlError (Gen.outside.Rows α)) := do
  let t'1 ← self.base.ask self.sql params
  let left := t'1
  return ({ left := left } : (Gen.outside.Rows α))

def Gen.outside.is_dir {α : Type} [Num α] (path : String) : Bool :=
  Rs.World.isDir path

def Gen.outside.environment {α : Type} [Num α] (name : String) : (Option String) :=
  Rs.World.environment name

def Gen.outside.var_os {α : Type} [Num α] (name : String) : (Option String) :=
  (Gen.outside.environment (α := α)) name

def Gen.outside.var {α : Type} [Num α] (name : String) : (Except Unit String) :=
  match (Gen.outside.environment (α := α)) name with | some text => .ok text | none => .error ()

def Gen.outside.is_file {α : Type} [Num α] (path : String) : Bool :=
  Rs.World.isFile path

def Gen.outside.IoError.new {α : Type} [Num α] (code : Gen.outside.ErrorKind) (text : String) : Gen.outside.IoError :=
  ({ code := code, text := text } : Gen.outside.IoError)

def Gen.outside.file_bytes {α : Type} [Num α] (path : String) : (Option (Array Int)) :=
  Rs.World.files path

def Gen.outside.read {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError (Array Int)) :=
  match (Gen.outside.file_bytes (α := α)) path with | some bytes => .ok bytes | none => .error ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.NotFound "No such file or directory (os error 2)")

def Gen.outside.read_to_string {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError String) := do
  let t'1 ← (Gen.outside.read (α := α)) path
  let bytes := t'1
  match Rs.fromUtf8 bytes with
  | .ok text =>
    return text
  | .error _ =>
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.InvalidData "stream did not contain valid UTF-8")

def Gen.outside.Connection.prepare_cached {α : Type} [Num α] (self : (Gen.outside.Connection α)) (sql : String) : (Except Gen.outside.SqlError (Gen.outside.Statement α)) :=
  Gen.outside.Connection.prepare (α := α) self sql

def Gen.outside.Row.get_text {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError String) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Text bytes =>
    return Rs.fromUtf8Lossy bytes
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

def Gen.outside.Statement.query_map {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) (read : ((Gen.outside.Row α) → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError T'))) := do
  let t'1 ← self.base.ask self.sql params
  let left := t'1
  return left.map (fun (row : (Gen.outside.Row α)) => read row)

def Gen.outside.Row.get_text_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option String)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Text bytes =>
    return some (Rs.fromUtf8Lossy bytes)
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

def Gen.outside.Connection.query_row {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.outside.Connection α)) (sql : String) (params : (Array (Gen.outside.ValueRef α))) (read : ((Gen.outside.Row α) → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError T') := do
  let t'1 ← self.ask sql params
  let rows := t'1
  match Rs.getO rows 0 with
  | some row =>
    read row
  | none =>
    throw Gen.outside.SqlError.QueryReturnedNoRows

def Gen.outside.Statement.query_row {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) (read : ((Gen.outside.Row α) → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError T') :=
  (Gen.outside.Connection.query_row (α := α) self.base self.sql params read : (Except Gen.outside.SqlError T'))

def Gen.outside.File.read_to_end {α : Type} [Num α] (self : Gen.outside.File) (out : (Array Int)) : (Except Gen.outside.IoError (Int × Gen.outside.File × (Array Int))) := do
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

def Gen.outside.File.seek {α : Type} [Num α] (self : Gen.outside.File) (to : Gen.outside.SeekFrom) : (Except Gen.outside.IoError (Int × Gen.outside.File)) := do
  let mut self := self
  let size := Rs.wrapI 64 (Int.ofNat self.bytes.size)
  let next := match to with | Gen.outside.SeekFrom.Start n => Rs.wrapI 64 n | Gen.outside.SeekFrom.End n => size + n | Gen.outside.SeekFrom.Current n => (Rs.wrapI 64 self.at') + n
  if next < (0 : Int) then
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.InvalidInput "Invalid argument (os error 22)")
  self := ({ self with at' := Rs.wrapU 64 next } : Gen.outside.File)
  return (self.at', self)

def Gen.outside.Row.get_int_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

def Gen.outside.unix_seconds {α : Type} [Num α] : Int :=
  Rs.World.seconds

def Gen.outside.optional {α : Type} [Num α] {T' : Type} [Inhabited T'] (result : (Except Gen.outside.SqlError T')) : (Except Gen.outside.SqlError (Option T')) :=
  match result with | .ok value => .ok (some value) | .error Gen.outside.SqlError.QueryReturnedNoRows => .ok none | .error error => .error error

def Gen.outside.IoError.other {α : Type} [Num α] (text : String) : Gen.outside.IoError :=
  ({ code := Gen.outside.ErrorKind.Other, text := text } : Gen.outside.IoError)

def Gen.outside.IoError.to_string {α : Type} [Num α] (self : Gen.outside.IoError) : String :=
  self.text

structure Gen.outside.NulError where
deriving Inhabited, Repr, DecidableEq

structure Gen.outside.Utf8Error where
deriving Inhabited, Repr, DecidableEq

def Gen.outside.File.open' {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError Gen.outside.File) :=
  match (Gen.outside.file_bytes (α := α)) path with | some bytes => .ok ({ bytes := bytes, at' := (0 : Int) } : Gen.outside.File) | none => .error ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.NotFound "No such file or directory (os error 2)")

def Gen.outside.File.read_exact_len {α : Type} [Num α] (self : Gen.outside.File) (len : Int) : (Except Gen.outside.IoError ((Array Int) × Gen.outside.File)) := do
  let mut self := self
  let from' := self.at'
  if (from' + len) > (Int.ofNat self.bytes.size) then
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.UnexpectedEof "failed to fill whole buffer")
  let out := Rs.slice self.bytes from' (from' + len)
  self := ({ self with at' := self.at' + len } : Gen.outside.File)
  return (out, self)

def Gen.outside.IoError.kind {α : Type} [Num α] (self : Gen.outside.IoError) : Gen.outside.ErrorKind :=
  self.code

def Gen.outside.Row.as_ref {α : Type} [Num α] (self : (Gen.outside.Row α)) : (Gen.outside.Row α) :=
  self

def Gen.outside.Row.get_bytes {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Array Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Blob value =>
    return value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

def Gen.outside.Row.get_bytes_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option (Array Int))) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Blob value =>
    return some value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

def Gen.outside.Row.get_int {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError Int) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Integer value =>
    return value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

def Gen.outside.Row.get_real {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError α) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Real value =>
    return value
  | Gen.outside.ValueRef.Integer value =>
    return (Num.ofInt value : α)
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

def Gen.outside.Row.get_real_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option α)) := do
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

def Gen.outside.Statement.exists' {α : Type} [Num α] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) : (Except Gen.outside.SqlError Bool) := do
  let t'1 ← self.base.ask self.sql params
  let left := t'1
  return !left.isEmpty

def Gen.outside.ValueRef.beq {α : Type} [Num α] (a b : (Gen.outside.ValueRef α)) : Bool :=
  match a, b with
  | .Null , .Null  => true
  | .Integer x0, .Integer y0 => (decide (x0 = y0))
  | .Real x0, .Real y0 => (decide (Num.eq x0 y0))
  | .Text x0, .Text y0 => (decide (x0 = y0))
  | .Blob x0, .Blob y0 => (decide (x0 = y0))
  | _, _ => false

end ProjModel
