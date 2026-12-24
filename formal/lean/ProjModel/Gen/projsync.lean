-- Written by formal/extract from src/projsync.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projsync.Bbox (α : Type) where
  west : α
  south : α
  east : α
  north : α
deriving Inhabited

def Gen.projsync.Bbox.beq {α : Type} [Num α] (a b : (Gen.projsync.Bbox α)) : Bool :=
  (decide (Num.eq a.west b.west)) && (decide (Num.eq a.south b.south)) && (decide (Num.eq a.east b.east)) && (decide (Num.eq a.north b.north))

def Gen.projsync.Bbox.new {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Gen.projsync.Bbox α) := Id.run do
  let (west'1, east'2) := (west, east)
  let mut west'1 := west'1
  let mut east'2 := east'2
  if (west'1 > (180.0 : α)) ∧ (east'2 > west'1) then
    west'1 := west'1 - (360.0 : α)
    east'2 := east'2 - (360.0 : α)
  else
    if (west'1 < (-180.0 : α)) ∧ (east'2 > west'1) then
      west'1 := west'1 + (360.0 : α)
      east'2 := east'2 + (360.0 : α)
    else
      if (((Num.abs west'1) < (180.0 : α)) ∧ ((Num.abs east'2) < (180.0 : α))) ∧ (east'2 < west'1) then
        east'2 := east'2 + (360.0 : α)
  return ({ west := west'1, south := south, east := east'2, north := north } : (Gen.projsync.Bbox α))

structure Gen.projsync.DownloadError where
  url : String
deriving Inhabited, Repr, DecidableEq

def Gen.projsync.DownloadError.fmt {α : Type} [Num α] (self : Gen.projsync.DownloadError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ("cannot download " ++ self.url)
  .ok ()
  return f

def Gen.projsync.DownloadError.url' {α : Type} [Num α] (self : Gen.projsync.DownloadError) : String :=
  self.url

inductive Gen.projsync.Geometry (α : Type) where
  | Absent
  | Unusable
  | World (south : α) (north : α)
  | Bounds (west : α) (south : α) (east : α) (north : α)
deriving Inhabited

structure Gen.projsync.Entry (α : Type) where
  name : String
  source_id : (Option String)
  area_of_use : (Option String)
  file_size : Int
  version_added : (Option String)
  version_removed : (Option String)
  geometry : (Gen.projsync.Geometry α)
deriving Inhabited

def Gen.projsync.Geometry.beq {α : Type} [Num α] (a b : (Gen.projsync.Geometry α)) : Bool :=
  match a, b with
  | .Absent , .Absent  => true
  | .Unusable , .Unusable  => true
  | .World x0 x1, .World y0 y1 => (decide (Num.eq x0 y0)) && (decide (Num.eq x1 y1))
  | .Bounds x0 x1 x2 x3, .Bounds y0 y1 y2 y3 => (decide (Num.eq x0 y0)) && (decide (Num.eq x1 y1)) && (decide (Num.eq x2 y2)) && (decide (Num.eq x3 y3))
  | _, _ => false

def Gen.projsync.Entry.beq {α : Type} [Num α] (a b : (Gen.projsync.Entry α)) : Bool :=
  (decide (a.name = b.name)) && (decide (a.source_id = b.source_id)) && (decide (a.area_of_use = b.area_of_use)) && (decide (a.file_size = b.file_size)) && (decide (a.version_added = b.version_added)) && (decide (a.version_removed = b.version_removed)) && (Gen.projsync.Geometry.beq (α := α) a.geometry b.geometry)

def Gen.projsync.INDEX_FILE_NAME {α : Type} [Num α] : String :=
  "files.geojson"

structure Gen.projsync.Index (α : Type) where
  entries : (Array (Gen.projsync.Entry α))
deriving Inhabited

def Gen.projsync.Index.beq {α : Type} [Num α] (a b : (Gen.projsync.Index α)) : Bool :=
  (a.entries.size == b.entries.size && (a.entries.zip b.entries).all fun x => (Gen.projsync.Entry.beq (α := α) x.1 x.2))

def Gen.projsync.Index.entries' {α : Type} [Num α] (self : (Gen.projsync.Index α)) : (Array (Gen.projsync.Entry α)) :=
  self.entries

structure Gen.projsync.IndexError where
  f0 : String
deriving Inhabited, Repr, DecidableEq

inductive Gen.projsync.Json (α : Type) where
  | Null
  | Bool
  | Number (value : α) (unsigned : (Option Int))
  | Str (f0 : String)
  | Array (f0 : (_root_.Array (Gen.projsync.Json α)))
  | Object (f0 : (_root_.Array (String × (Gen.projsync.Json α))))

instance Gen.projsync.Json.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.projsync.Json α) := ⟨.Null⟩

partial def Gen.projsync.Json.beq {α : Type} [Num α] (a b : (Gen.projsync.Json α)) : _root_.Bool :=
  match a, b with
  | .Null , .Null  => true
  | .Bool , .Bool  => true
  | .Number x0 x1, .Number y0 y1 => (decide (Num.eq x0 y0)) && (decide (x1 = y1))
  | .Str x0, .Str y0 => (decide (x0 = y0))
  | .Array x0, .Array y0 => (x0.size == y0.size && (x0.zip y0).all fun x => (Gen.projsync.Json.beq (α := α) x.1 x.2))
  | .Object x0, .Object y0 => (x0.size == y0.size && (x0.zip y0).all fun x => ((decide (x.1.1 = x.2.1)) && (Gen.projsync.Json.beq (α := α) x.1.2 x.2.2)))
  | _, _ => false

def Gen.projsync.MAX_DEPTH {α : Type} [Num α] : Int :=
  (128 : Int)

inductive Gen.projsync.SpatialTest where
  | Intersects
  | Contains
deriving Inhabited, Repr, DecidableEq
def Gen.projsync.SpatialTest.toIdx : Gen.projsync.SpatialTest → Int
  | .Intersects => 0
  | .Contains => 1

inductive Gen.projsync.VersionFiltering where
  | Apply
  | Ignore
deriving Inhabited, Repr, DecidableEq
def Gen.projsync.VersionFiltering.toIdx : Gen.projsync.VersionFiltering → Int
  | .Apply => 0
  | .Ignore => 1

inductive Gen.projsync.WorldCoverage where
  | Include
  | Exclude
deriving Inhabited, Repr, DecidableEq
def Gen.projsync.WorldCoverage.toIdx : Gen.projsync.WorldCoverage → Int
  | .Include => 0
  | .Exclude => 1

structure Gen.projsync.Query (α : Type) where
  source_id : String
  area_of_use : String
  file : String
  bbox : (Option (Gen.projsync.Bbox α))
  all : Bool
  spatial_test : Gen.projsync.SpatialTest
  world_coverage : Gen.projsync.WorldCoverage
  version_filtering : Gen.projsync.VersionFiltering
deriving Inhabited

def Gen.projsync.Query.beq {α : Type} [Num α] (a b : (Gen.projsync.Query α)) : Bool :=
  (decide (a.source_id = b.source_id)) && (decide (a.area_of_use = b.area_of_use)) && (decide (a.file = b.file)) && (match a.bbox, b.bbox with | some x, some y => (Gen.projsync.Bbox.beq (α := α) x y) | none, none => true | _, _ => false) && (decide (a.all = b.all)) && (decide (a.spatial_test = b.spatial_test)) && (decide (a.world_coverage = b.world_coverage)) && (decide (a.version_filtering = b.version_filtering))

structure Gen.projsync.Reader where
  bytes : (Array Int)
  text : String
  position : Int
deriving Inhabited, Repr, DecidableEq

def Gen.projsync.Reader.enter {α : Type} [Num α] (self : Gen.projsync.Reader) (depth : Int) : (Except String Unit) :=
  if depth ≥ (Gen.projsync.MAX_DEPTH (α := α) : Int) then (.error "Too deep nesting in JSON content") else (.ok ())

def Gen.projsync.Reader.error {α : Type} [Num α] (self : Gen.projsync.Reader) (what : String) : String :=
  ("[json.exception.parse_error] at byte " ++ (toString self.position) ++ ": " ++ what)

def Gen.projsync.Reader.literal {α : Type} [Num α] (self : Gen.projsync.Reader) (word : String) (value : (Gen.projsync.Json α)) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) := do
  let mut self := self
  if ((Rs.bytes word).toList.isPrefixOf (Rs.slice self.bytes self.position (Int.ofNat self.bytes.size)).toList) = true then
    self := ({ self with position := self.position + (Rs.slen word) } : Gen.projsync.Reader)
    return (value, self)
  else
    throw (Gen.projsync.Reader.error (α := α) self "invalid literal")

def Gen.projsync.Reader.peek {α : Type} [Num α] (self : Gen.projsync.Reader) : (Option Int) :=
  Rs.getO self.bytes self.position

def Gen.projsync.Reader.number {α : Type} [Num α] (self : Gen.projsync.Reader) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) := do
  let mut self := self
  let start := self.position
  if (Gen.projsync.Reader.peek (α := α) self) = (some (45 : Int)) then
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  let digits_start := self.position
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Gen.projsync.Reader.peek (α := α) self)).getD false) = true) then break
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  if self.position = digits_start then
    throw (Gen.projsync.Reader.error (α := α) self "invalid number")
  let mut integer := true
  if (Gen.projsync.Reader.peek (α := α) self) = (some (46 : Int)) then
    integer := false
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Gen.projsync.Reader.peek (α := α) self)).getD false) = true) then break
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  if (match Gen.projsync.Reader.peek (α := α) self with | .some 101 | .some 69 => true | _ => false) = true then
    integer := false
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    if (match Gen.projsync.Reader.peek (α := α) self with | .some 43 | .some 45 => true | _ => false) = true then
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Gen.projsync.Reader.peek (α := α) self)).getD false) = true) then break
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  let literal := Rs.sliceStr self.text start self.position
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.projsync.Reader.error (α := α) self "invalid number") (Rs.parseF literal : Except Unit α)
  let value := t'1
  let unsigned := if integer = true then (Rs.parseInt 0 (2 ^ 64 - 1) literal).toOption else none
  return (Gen.projsync.Json.Number value unsigned, self)

def Gen.projsync.Reader.skip_space {α : Type} [Num α] (self : Gen.projsync.Reader) : Gen.projsync.Reader := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (byte : Int) => decide ((byte = (32 : Int)) ∨ (byte = (9 : Int)) ∨ (byte = (10 : Int)) ∨ (byte = (13 : Int)))) (Rs.getO self.bytes self.position)).getD false) = true) then break
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  return self

def Gen.projsync.atoi {α : Type} [Num α] (text : String) : Int :=
  (let trimmed := Rs.trimStart text; let (sign, digits) := match Rs.stripPrefix trimmed (Rs.pChar '-') with | .some rest => ((-1 : Int), rest) | .none => ((1 : Int), (Rs.stripPrefix trimmed (Rs.pChar '+')).getD trimmed); let number := String.ofList (Rs.takeWhileA (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.chars digits)).toList; (Option.map (fun (value : Int) => sign * value) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) number).toOption).getD (0 : Int))

def Gen.projsync.file_name_of {α : Type} [Num α] (url : String) : (Option String) := do
  let t'1 ← Rs.getO (Rs.split url (Rs.pChar '?')) 0
  let without_query := t'1
  let t'2 ← Rs.getO (Rs.split without_query (Rs.pChar '/')).reverse 0
  let name := t'2
  if (((!name.isEmpty) && (decide (name ≠ "."))) && (decide (name ≠ ".."))) then some name else none

def Gen.projsync.member {α : Type} [Num α] (members : (Array (String × (Gen.projsync.Json α)))) (key : String) : (Option (Gen.projsync.Json α)) :=
  Option.map (fun ((_, value) : (String × (Gen.projsync.Json α))) => value) (members.reverse.find? (fun ((name, _) : (String × (Gen.projsync.Json α))) => decide (name = key)))

def Gen.projsync.version_pair {α : Type} [Num α] (text : String) : (Option (Int × Int)) := do
  let mut parts := Rs.split text (Rs.pChar '.')
  let t'1 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let t'2 ← t'1
  let major := (Gen.projsync.atoi (α := α)) t'2
  let t'3 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let t'4 ← t'3
  let minor := (Gen.projsync.atoi (α := α)) t'4
  some (major, minor)

end ProjModel
