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

@[nospecialize] def Gen.outside.SqlError.to_string {α : Type} [Num α] (self : Gen.outside.SqlError) : String :=
  match self with | Gen.outside.SqlError.QueryReturnedNoRows => "Query returned no rows" | Gen.outside.SqlError.InvalidQuery => "Query is not read-only" | Gen.outside.SqlError.InvalidColumnType index name _ => "Invalid column type at index: " ++ (toString index) ++ ", name: " ++ name | Gen.outside.SqlError.ToSqlConversionFailure _ => "conversion" | Gen.outside.SqlError.Other text => text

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
  match value with | Gen.outside.ValueRef.Null => "n" | Gen.outside.ValueRef.Integer n => "i" ++ (toString n) | Gen.outside.ValueRef.Real x => "r{}" | Gen.outside.ValueRef.Text bytes => "t" ++ (Rs.fromUtf8Lossy bytes) | Gen.outside.ValueRef.Blob _ => "b"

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

@[nospecialize] def Gen.outside.Row.column_count {α : Type} [Num α] (self : (Gen.outside.Row α)) : Int :=
  Int.ofNat self.cells.size

@[nospecialize] def Gen.outside.is_dir {α : Type} [Num α] (path : String) : Bool :=
  Rs.World.isDir path

@[nospecialize] def Gen.outside.environment {α : Type} [Num α] (name : String) : (Option String) :=
  Rs.World.environment name

@[nospecialize] def Gen.outside.var_os {α : Type} [Num α] (name : String) : (Option String) :=
  (Gen.outside.environment (α := α)) name

@[nospecialize] def Gen.outside.var {α : Type} [Num α] (name : String) : (Except Unit String) :=
  match (Gen.outside.environment (α := α)) name with | some text => .ok text | none => .error ()

@[nospecialize] def Gen.outside.is_file {α : Type} [Num α] (path : String) : Bool :=
  Rs.World.isFile path

@[nospecialize] def Gen.outside.IoError.new {α : Type} [Num α] (code : Gen.outside.ErrorKind) (text : String) : Gen.outside.IoError :=
  ({ code := code, text := text } : Gen.outside.IoError)

@[nospecialize] def Gen.outside.file_bytes {α : Type} [Num α] (path : String) : (Option (Array Int)) :=
  Rs.World.files path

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

@[nospecialize] def Gen.outside.Connection.prepare_cached {α : Type} [Num α] (self : (Gen.outside.Connection α)) (sql : String) : (Except Gen.outside.SqlError (Gen.outside.Statement α)) :=
  Gen.outside.Connection.prepare (α := α) self sql

@[nospecialize] def Gen.outside.Statement.query_map {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) (read : ((Gen.outside.Row α) → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError T'))) := do
  let t'1 ← self.base.ask self.sql params
  let left := t'1
  return left.map (fun (row : (Gen.outside.Row α)) => read row)

@[nospecialize] def Gen.outside.Row.get_text_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option String)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Text bytes =>
    return some (Rs.fromUtf8Lossy bytes)
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.Connection.query_row {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.outside.Connection α)) (sql : String) (params : (Array (Gen.outside.ValueRef α))) (read : ((Gen.outside.Row α) → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError T') := do
  let t'1 ← self.ask sql params
  let rows := t'1
  match Rs.getO rows 0 with
  | some row =>
    read row
  | none =>
    throw Gen.outside.SqlError.QueryReturnedNoRows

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

@[nospecialize] def Gen.outside.Row.get_int_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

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

@[nospecialize] def Gen.outside.IoError.to_string {α : Type} [Num α] (self : Gen.outside.IoError) : String :=
  self.text

@[nospecialize] def Gen.outside.optional {α : Type} [Num α] {T' : Type} [Inhabited T'] (result : (Except Gen.outside.SqlError T')) : (Except Gen.outside.SqlError (Option T')) :=
  match result with | .ok value => .ok (some value) | .error Gen.outside.SqlError.QueryReturnedNoRows => .ok none | .error error => .error error

structure Gen.outside.NulError where
deriving Inhabited, Repr, DecidableEq

structure Gen.outside.Utf8Error where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.outside.File.open' {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError Gen.outside.File) :=
  match (Gen.outside.file_bytes (α := α)) path with | some bytes => .ok ({ bytes := bytes, at' := (0 : Int) } : Gen.outside.File) | none => .error ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.NotFound "No such file or directory (os error 2)")

@[nospecialize] def Gen.outside.Row.get_real {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError α) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Real value =>
    return value
  | Gen.outside.ValueRef.Integer value =>
    return (Num.ofInt value : α)
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.File.read_exact_len {α : Type} [Num α] (self : Gen.outside.File) (len : Int) : (Except Gen.outside.IoError ((Array Int) × Gen.outside.File)) := do
  let mut self := self
  let from' := self.at'
  if (from' + len) > (Int.ofNat self.bytes.size) then
    throw ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.UnexpectedEof "failed to fill whole buffer")
  let out := Rs.slice self.bytes from' (from' + len)
  self := ({ self with at' := self.at' + len } : Gen.outside.File)
  return (out, self)

@[nospecialize] def Gen.outside.IoError.kind {α : Type} [Num α] (self : Gen.outside.IoError) : Gen.outside.ErrorKind :=
  self.code

@[nospecialize] def Gen.outside.Row.as_ref {α : Type} [Num α] (self : (Gen.outside.Row α)) : (Gen.outside.Row α) :=
  self

@[nospecialize] def Gen.outside.Row.get_bytes {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Array Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Blob value =>
    return value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.Row.get_bytes_opt {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option (Array Int))) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Blob value =>
    return some value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

@[nospecialize] def Gen.outside.Row.get_int {α : Type} [Num α] (self : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError Int) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) self index
  match t'1 with
  | Gen.outside.ValueRef.Integer value =>
    return value
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Null)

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

@[nospecialize] def Gen.outside.Statement.exists' {α : Type} [Num α] (self : (Gen.outside.Statement α)) (params : (Array (Gen.outside.ValueRef α))) : (Except Gen.outside.SqlError Bool) := do
  let t'1 ← self.base.ask self.sql params
  let left := t'1
  return !left.isEmpty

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

end ProjModel
