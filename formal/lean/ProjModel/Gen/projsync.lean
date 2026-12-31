-- Written by formal/extract from src/projsync.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s01
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.network_cache.s01
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s01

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

@[nospecialize] def Gen.projsync.Bbox.new {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Gen.projsync.Bbox α) := Id.run do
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

inductive Gen.projsync.Decision (α : Type) where
  | TooRecent (entry : (Gen.projsync.Entry α)) (version : String)
  | Removed (entry : (Gen.projsync.Entry α)) (version : String)
  | Matched (f0 : (Gen.projsync.Entry α))
deriving Inhabited

@[nospecialize] def Gen.projsync.INDEX_FILE_NAME {α : Type} [Num α] : String :=
  "files.geojson"

structure Gen.projsync.Index (α : Type) where
  entries : (Array (Gen.projsync.Entry α))
deriving Inhabited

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

structure Gen.projsync.Reader where
  bytes : (Array Int)
  text : String
  position : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projsync.Reader.error {α : Type} [Num α] (self : Gen.projsync.Reader) (what : String) : String :=
  "[json.exception.parse_error] at byte " ++ (toString self.position) ++ ": " ++ what

@[nospecialize] def Gen.projsync.Reader.skip_space {α : Type} [Num α] (self : Gen.projsync.Reader) : Gen.projsync.Reader := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (byte : Int) => decide ((byte = (32 : Int)) ∨ (byte = (9 : Int)) ∨ (byte = (10 : Int)) ∨ (byte = (13 : Int)))) (Rs.getO self.bytes self.position)).getD false) = true) then break
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  return self

@[nospecialize] def Gen.projsync.MAX_DEPTH {α : Type} [Num α] : Int :=
  (128 : Int)

@[nospecialize] def Gen.projsync.Reader.enter {α : Type} [Num α] (self : Gen.projsync.Reader) (depth : Int) : (Except String Unit) :=
  if depth ≥ (Gen.projsync.MAX_DEPTH (α := α) : Int) then (.error "Too deep nesting in JSON content") else (.ok ())

@[nospecialize] def Gen.projsync.Reader.peek {α : Type} [Num α] (self : Gen.projsync.Reader) : (Option Int) :=
  Rs.getO self.bytes self.position

@[nospecialize] def Gen.projsync.Reader.literal {α : Type} [Num α] (self : Gen.projsync.Reader) (word : String) (value : (Gen.projsync.Json α)) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) := do
  let mut self := self
  if ((Rs.bytes word).toList.isPrefixOf (Rs.slice self.bytes self.position (Int.ofNat self.bytes.size)).toList) = true then
    self := ({ self with position := self.position + (Rs.slen word) } : Gen.projsync.Reader)
    return (value, self)
  else
    throw (Gen.projsync.Reader.error (α := α) self "invalid literal")

@[nospecialize] def Gen.projsync.Reader.number {α : Type} [Num α] (self : Gen.projsync.Reader) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) := do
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
  if (match Gen.projsync.Reader.peek (α := α) self with | some 101 | some 69 => true | _ => false) = true then
    integer := false
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    if (match Gen.projsync.Reader.peek (α := α) self with | some 43 | some 45 => true | _ => false) = true then
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Gen.projsync.Reader.peek (α := α) self)).getD false) = true) then break
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  let literal := Rs.sliceStr self.text start self.position
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.projsync.Reader.error (α := α) self "invalid number") (Rs.parseF literal : Except Unit α)
  let value := t'1
  let unsigned := if integer = true then (Rs.parseInt 0 (2 ^ 64 - 1) literal).toOption else none
  return (Gen.projsync.Json.Number value unsigned, self)

@[nospecialize] def Gen.projsync.Reader.hex4 {α : Type} [Num α] (self : Gen.projsync.Reader) : (Except String (Int × Gen.projsync.Reader)) := do
  let mut self := self
  let t'1 ← Rs.okOr ((if self.position ≤ (self.position + (4 : Int)) ∧ (self.position + (4 : Int)) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.position (self.position + (4 : Int))) else none).filter (fun (digits : (Array Int)) => digits.all (fun (x__ : Int) => Rs.isHex x__))) (Gen.projsync.Reader.error (α := α) self "bad unicode escape")
  let digits := t'1
  let t'2 ← Except.mapError (fun (_ : Unit) => Gen.projsync.Reader.error (α := α) self "bad unicode escape") (Rs.fromUtf8 digits)
  let text := t'2
  let t'3 ← Except.mapError (fun (_ : Unit) => Gen.projsync.Reader.error (α := α) self "bad unicode escape") (Rs.parseRadix 0 (2 ^ 32 - 1) text (16 : Int))
  let value := t'3
  self := ({ self with position := self.position + (4 : Int) } : Gen.projsync.Reader)
  return (value, self)

@[nospecialize] def Gen.projsync.Reader.unicode_escape {α : Type} [Num α] (self : Gen.projsync.Reader) : (Except String (Char × Gen.projsync.Reader)) := do
  let mut self := self
  let (t'1, t'2) ← Gen.projsync.Reader.hex4 (α := α) self
  self := t'2
  let first := t'1
  let mut t'3 : Int := default
  if (decide ((55296 : Int) ≤ first) && decide (first < (56320 : Int))) = true then
    if (if self.position ≤ (self.position + (2 : Int)) ∧ (self.position + (2 : Int)) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.position (self.position + (2 : Int))) else none) ≠ (some #[(92 : Int), (117 : Int)]) then
      throw (Gen.projsync.Reader.error (α := α) self "lone surrogate")
    self := ({ self with position := self.position + (2 : Int) } : Gen.projsync.Reader)
    let (t'4, t'5) ← Gen.projsync.Reader.hex4 (α := α) self
    self := t'5
    let second := t'4
    if ¬ ((decide ((56320 : Int) ≤ second) && decide (second < (57344 : Int))) = true) then
      throw (Gen.projsync.Reader.error (α := α) self "lone surrogate")
    t'3 := ((65536 : Int) + (Rs.shl (first - (55296 : Int)) (10 : Int))) + (second - (56320 : Int))
  else
    t'3 := first
  let code := t'3
  let t'6 ← Rs.okOr (Rs.charOf code) (Gen.projsync.Reader.error (α := α) self "invalid code point")
  return (t'6, self)

@[nospecialize] def Gen.projsync.Reader.string {α : Type} [Num α] (self : Gen.projsync.Reader) : (Except String (String × Gen.projsync.Reader)) := do
  let mut self := self
  self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  let mut out : String := ""
  for _ in [0:Rs.loopFuel] do
    let some byte := Gen.projsync.Reader.peek (α := α) self
      | throw (Gen.projsync.Reader.error (α := α) self "unterminated string")
    let t'2 := byte
    match t'2 with
    | 34 =>
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
      return (out, self)
    | 92 =>
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
      let t'5 ← Rs.okOr (Gen.projsync.Reader.peek (α := α) self) (Gen.projsync.Reader.error (α := α) self "bad escape")
      let escape := t'5
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
      match escape with
      | 34 =>
        out := out.push '"'
      | 92 =>
        out := out.push '\\'
      | 47 =>
        out := out.push '/'
      | 98 =>
        out := out.push '\x08'
      | 102 =>
        out := out.push '\x0c'
      | 110 =>
        out := out.push '\n'
      | 114 =>
        out := out.push '\r'
      | 116 =>
        out := out.push '\t'
      | 117 =>
        let (t'15, t'16) ← Gen.projsync.Reader.unicode_escape (α := α) self
        self := t'16
        out := out.push t'15
      | _ =>
        throw (Gen.projsync.Reader.error (α := α) self "bad escape")
    | _ =>
      let part__19 := t'2
      if ((0 : Int) ≤ part__19 ∧ part__19 ≤ (31 : Int)) then
        throw (Gen.projsync.Reader.error (α := α) self "control character in a string")
      else
        match t'2 with
        | _ =>
          let rest := Rs.sliceStr self.text self.position (Rs.slen self.text)
          let t'21 ← Rs.okOr (Rs.getO (Rs.chars rest) 0) (Gen.projsync.Reader.error (α := α) self "bad text")
          let ch := t'21
          out := out.push ch
          self := ({ self with position := self.position + (Int.ofNat ch.utf8Size) } : Gen.projsync.Reader)
  throw default

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.projsync.Reader.array.Cycle (α : Type) [Num α] where
  projsync_Reader_array : ∀ (self : Gen.projsync.Reader) (depth : Int), (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader))
  projsync_Reader_object : ∀ (self : Gen.projsync.Reader) (depth : Int), (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader))
  projsync_Reader_value : ∀ (self : Gen.projsync.Reader) (depth : Int), (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader))

@[nospecialize] def Gen.projsync.Reader.array.once {α : Type} [Num α] (rec' : Unit → Gen.projsync.Reader.array.Cycle α) (self : Gen.projsync.Reader) (depth : Int) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) := do
  let mut self := self
  let t'1 ← Gen.projsync.Reader.enter (α := α) self depth
  self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  let mut items : (Array (Gen.projsync.Json α)) := #[]
  let t'3 := Gen.projsync.Reader.skip_space (α := α) self
  self := t'3
  if (Gen.projsync.Reader.peek (α := α) self) = (some (93 : Int)) then
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    return (Gen.projsync.Json.Array items, self)
  for _ in [0:Rs.loopFuel] do
    let (t'4, t'5) ← (rec' ()).projsync_Reader_value self depth
    self := t'5
    items := items.push t'4
    let t'7 := Gen.projsync.Reader.skip_space (α := α) self
    self := t'7
    match Gen.projsync.Reader.peek (α := α) self with
    | some 44 =>
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    | some 93 =>
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
      return (Gen.projsync.Json.Array items, self)
    | _ =>
      throw (Gen.projsync.Reader.error (α := α) self "expected ',' or ']'")
  throw default

@[nospecialize] def Gen.projsync.Reader.object.once {α : Type} [Num α] (rec' : Unit → Gen.projsync.Reader.array.Cycle α) (self : Gen.projsync.Reader) (depth : Int) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) := do
  let mut self := self
  let t'1 ← Gen.projsync.Reader.enter (α := α) self depth
  self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  let mut members : (Array (String × (Gen.projsync.Json α))) := #[]
  let t'3 := Gen.projsync.Reader.skip_space (α := α) self
  self := t'3
  if (Gen.projsync.Reader.peek (α := α) self) = (some (125 : Int)) then
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    return (Gen.projsync.Json.Object members, self)
  for _ in [0:Rs.loopFuel] do
    let t'5 := Gen.projsync.Reader.skip_space (α := α) self
    self := t'5
    if (Gen.projsync.Reader.peek (α := α) self) ≠ (some (34 : Int)) then
      throw (Gen.projsync.Reader.error (α := α) self "expected a key")
    let (t'6, t'7) ← Gen.projsync.Reader.string (α := α) self
    self := t'7
    let key := t'6
    let t'9 := Gen.projsync.Reader.skip_space (α := α) self
    self := t'9
    if (Gen.projsync.Reader.peek (α := α) self) ≠ (some (58 : Int)) then
      throw (Gen.projsync.Reader.error (α := α) self "expected ':'")
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    let (t'10, t'11) ← (rec' ()).projsync_Reader_value self depth
    self := t'11
    let value := t'10
    members := members.push (key, value)
    let t'13 := Gen.projsync.Reader.skip_space (α := α) self
    self := t'13
    match Gen.projsync.Reader.peek (α := α) self with
    | some 44 =>
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    | some 125 =>
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
      return (Gen.projsync.Json.Object members, self)
    | _ =>
      throw (Gen.projsync.Reader.error (α := α) self "expected ',' or '}'")
  throw default

@[nospecialize] def Gen.projsync.Reader.value.once {α : Type} [Num α] (rec' : Unit → Gen.projsync.Reader.array.Cycle α) (self : Gen.projsync.Reader) (depth : Int) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) := do
  let mut self := self
  let t'2 := Gen.projsync.Reader.skip_space (α := α) self
  self := t'2
  let t'3 := Gen.projsync.Reader.peek (α := α) self
  match t'3 with
  | some 123 =>
    let t'7 := (rec' ()).projsync_Reader_object self (depth + (1 : Int))
    match t'7 with
    | .ok (t'5, t'6) =>
      self := t'6
    | .error _ => pure ()
    let t'8 ← Except.map (fun x => x.1) t'7
    return (t'8, self)
  | some 91 =>
    let t'12 := (rec' ()).projsync_Reader_array self (depth + (1 : Int))
    match t'12 with
    | .ok (t'10, t'11) =>
      self := t'11
    | .error _ => pure ()
    let t'13 ← Except.map (fun x => x.1) t'12
    return (t'13, self)
  | some 34 =>
    let t'17 := Gen.projsync.Reader.string (α := α) self
    match t'17 with
    | .ok (t'15, t'16) =>
      self := t'16
    | .error _ => pure ()
    let t'18 ← Except.map Gen.projsync.Json.Str (Except.map (fun x => x.1) t'17)
    return (t'18, self)
  | some 116 =>
    let t'22 := Gen.projsync.Reader.literal (α := α) self "true" Gen.projsync.Json.Bool
    match t'22 with
    | .ok (t'20, t'21) =>
      self := t'21
    | .error _ => pure ()
    let t'23 ← Except.map (fun x => x.1) t'22
    return (t'23, self)
  | some 102 =>
    let t'27 := Gen.projsync.Reader.literal (α := α) self "false" Gen.projsync.Json.Bool
    match t'27 with
    | .ok (t'25, t'26) =>
      self := t'26
    | .error _ => pure ()
    let t'28 ← Except.map (fun x => x.1) t'27
    return (t'28, self)
  | some 110 =>
    let t'32 := Gen.projsync.Reader.literal (α := α) self "null" Gen.projsync.Json.Null
    match t'32 with
    | .ok (t'30, t'31) =>
      self := t'31
    | .error _ => pure ()
    let t'33 ← Except.map (fun x => x.1) t'32
    return (t'33, self)
  | some byte =>
    if ((byte = (45 : Int)) ∨ ((Rs.isDigit byte) = true)) then
      let t'37 := Gen.projsync.Reader.number (α := α) self
      match t'37 with
      | .ok (t'35, t'36) =>
        self := t'36
      | .error _ => pure ()
      let t'38 ← Except.map (fun x => x.1) t'37
      return (t'38, self)
    else
      match t'3 with
      | _ =>
        throw (Gen.projsync.Reader.error (α := α) self "unexpected character")
  | _ =>
    match t'3 with
    | _ =>
      throw (Gen.projsync.Reader.error (α := α) self "unexpected character")

@[nospecialize] def Gen.projsync.Reader.array.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.projsync.Reader.array.Cycle α :=
  match n with
  | 0 => fun _ => {
      projsync_Reader_array := fun self depth => default
      projsync_Reader_object := fun self depth => default
      projsync_Reader_value := fun self depth => default
    }
  | n + 1 => fun _ => {
      projsync_Reader_array := fun self depth => Gen.projsync.Reader.array.once (α := α) (Gen.projsync.Reader.array.deep (α := α) n) self depth
      projsync_Reader_object := fun self depth => Gen.projsync.Reader.object.once (α := α) (Gen.projsync.Reader.array.deep (α := α) n) self depth
      projsync_Reader_value := fun self depth => Gen.projsync.Reader.value.once (α := α) (Gen.projsync.Reader.array.deep (α := α) n) self depth
    }

@[nospecialize] def Gen.projsync.Reader.array {α : Type} [Num α] (self : Gen.projsync.Reader) (depth : Int) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) :=
  Gen.projsync.Reader.array.once (α := α) (Gen.projsync.Reader.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.projsync.Reader.object {α : Type} [Num α] (self : Gen.projsync.Reader) (depth : Int) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) :=
  Gen.projsync.Reader.object.once (α := α) (Gen.projsync.Reader.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.projsync.Reader.value {α : Type} [Num α] (self : Gen.projsync.Reader) (depth : Int) : (Except String ((Gen.projsync.Json α) × Gen.projsync.Reader)) :=
  Gen.projsync.Reader.value.once (α := α) (Gen.projsync.Reader.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.projsync.Json.parse {α : Type} [Num α] (text : String) : (Except String (Gen.projsync.Json α)) := do
  let mut parser := ({ bytes := Rs.bytes text, text := text, position := (0 : Int) } : Gen.projsync.Reader)
  let (t'1, t'2) ← Gen.projsync.Reader.value (α := α) parser (0 : Int)
  parser := t'2
  let value := t'1
  let t'4 := Gen.projsync.Reader.skip_space (α := α) parser
  parser := t'4
  if parser.position ≠ (Int.ofNat parser.bytes.size) then
    throw (Gen.projsync.Reader.error (α := α) parser "unexpected trailing characters")
  return value

@[nospecialize] def Gen.projsync.get_bbox.once {α : Type} [Num α] (rec' : ∀ (json : (Gen.projsync.Json α)), (Array α)) (json : (Gen.projsync.Json α)) : (Array α) := Id.run do
  let Gen.projsync.Json.Array items := json
    | return #[]
  let t'2 := items
  let part__3 := t'2
  if ((part__3.size = 2) ∧ ((match Rs.idx part__3 0 with | Gen.projsync.Json.Number x _ => true | _ => false) = true) ∧ ((match Rs.idx part__3 1 with | Gen.projsync.Json.Number y _ => true | _ => false) = true)) then
    let (x) := (match Rs.idx part__3 0 with | Gen.projsync.Json.Number x _ => (x) | _ => default : α)
    let (y) := (match Rs.idx part__3 1 with | Gen.projsync.Json.Number y _ => (y) | _ => default : α)
    return #[x, y, x, y]
  else
    match t'2 with
    | _ =>
      pure ()
  let mut result : (Array α) := #[]
  for item in items do
    if ¬ ((match item with | Gen.projsync.Json.Array _ => true | _ => false) = true) then
      continue
    let sub := (rec') item
    if (Int.ofNat sub.size) ≠ (4 : Int) then
      continue
    if result.isEmpty = true then
      result := sub
    else
      result := Rs.setIdx result (0 : Int) (Num.min (Rs.idx result (0 : Int)) (Rs.idx sub (0 : Int)))
      result := Rs.setIdx result (1 : Int) (Num.min (Rs.idx result (1 : Int)) (Rs.idx sub (1 : Int)))
      result := Rs.setIdx result (2 : Int) (Num.max (Rs.idx result (2 : Int)) (Rs.idx sub (2 : Int)))
      result := Rs.setIdx result (3 : Int) (Num.max (Rs.idx result (3 : Int)) (Rs.idx sub (3 : Int)))
  return result

@[nospecialize] def Gen.projsync.get_bbox.deep {α : Type} [Num α] (n : Nat) : ∀ (json : (Gen.projsync.Json α)), (Array α) :=
  match n with
  | 0 => fun json => default
  | n + 1 => fun json => Gen.projsync.get_bbox.once (α := α) (Gen.projsync.get_bbox.deep (α := α) n) json

@[nospecialize] def Gen.projsync.get_bbox {α : Type} [Num α] (json : (Gen.projsync.Json α)) : (Array α) :=
  Gen.projsync.get_bbox.once (α := α) (Gen.projsync.get_bbox.deep (α := α) Rs.loopFuel) json

@[nospecialize] def Gen.projsync.member {α : Type} [Num α] (members : (Array (String × (Gen.projsync.Json α)))) (key : String) : (Option (Gen.projsync.Json α)) :=
  Option.map (fun ((_, value) : (String × (Gen.projsync.Json α))) => value) (members.reverse.find? (fun ((name, _) : (String × (Gen.projsync.Json α))) => decide (name = key)))

@[nospecialize] def Gen.projsync.multipolygon_bounds {α : Type} [Num α] (polygons : (Array (Gen.projsync.Json α))) : (Array α) := Id.run do
  let mut found_minus_180 := false
  let mut found_plus_180 := false
  let mut boxes : (Array (Array α)) := #[]
  for polygon in polygons do
    if ¬ ((match polygon with | Gen.projsync.Json.Array _ => true | _ => false) = true) then
      continue
    let tmp := (Gen.projsync.get_bbox (α := α)) polygon
    if (Int.ofNat tmp.size) = (4 : Int) then
      if Num.eq (Rs.idx tmp (0 : Int)) (-180.0 : α) then
        found_minus_180 := true
      else
        if Num.eq (Rs.idx tmp (2 : Int)) (180.0 : α) then
          found_plus_180 := true
      boxes := boxes.push tmp
  let mut merged : (Array α) := #[]
  for bbox in boxes do
    let mut bbox := bbox
    if ((found_minus_180 = true) ∧ (found_plus_180 = true)) ∧ (Num.eq (Rs.idx bbox (0 : Int)) (-180.0 : α)) then
      bbox := Rs.setIdx bbox (0 : Int) (180.0 : α)
      bbox := Rs.setIdx bbox (2 : Int) ((Rs.idx bbox (2 : Int)) + (360.0 : α))
    if merged.isEmpty = true then
      merged := bbox
    else
      merged := Rs.setIdx merged (0 : Int) (Num.min (Rs.idx merged (0 : Int)) (Rs.idx bbox (0 : Int)))
      merged := Rs.setIdx merged (1 : Int) (Num.min (Rs.idx merged (1 : Int)) (Rs.idx bbox (1 : Int)))
      merged := Rs.setIdx merged (2 : Int) (Num.max (Rs.idx merged (2 : Int)) (Rs.idx bbox (2 : Int)))
      merged := Rs.setIdx merged (3 : Int) (Num.max (Rs.idx merged (3 : Int)) (Rs.idx bbox (3 : Int)))
  return merged

@[nospecialize] def Gen.projsync.geometry_of {α : Type} [Num α] (geometry : (Option (Gen.projsync.Json α))) : (Gen.projsync.Geometry α) := Id.run do
  let some (Gen.projsync.Json.Object members) := geometry
    | return Gen.projsync.Geometry.Absent
  let some coordinates := (Gen.projsync.member (α := α)) members "coordinates"
    | return Gen.projsync.Geometry.Unusable
  let Gen.projsync.Json.Array items := coordinates
    | return Gen.projsync.Geometry.Unusable
  let some (Gen.projsync.Json.Str kind) := (Gen.projsync.member (α := α)) members "type"
    | return Gen.projsync.Geometry.Unusable
  let bounds := if kind = "MultiPolygon" then ((Gen.projsync.multipolygon_bounds (α := α)) items) else ((Gen.projsync.get_bbox (α := α)) coordinates)
  let t'2 := bounds
  if ¬ ((t'2.size = 4)) then
    return Gen.projsync.Geometry.Unusable
  let west := Rs.idx t'2 0
  let south := Rs.idx t'2 1
  let east := Rs.idx t'2 2
  let north := Rs.idx t'2 3
  if ((east - west) > (359.0 : α)) ∧ ((north - south) > (179.0 : α)) then
    return Gen.projsync.Geometry.World south north
  return Gen.projsync.Geometry.Bounds west south east north

@[nospecialize] def Gen.projsync.entry_of {α : Type} [Num α] (feature : (Gen.projsync.Json α)) : (Option (Gen.projsync.Entry α)) := do
  let Gen.projsync.Json.Object members := feature
    | return (← none)
  let t'2 ← (Gen.projsync.member (α := α)) members "properties"
  let Gen.projsync.Json.Object properties := t'2
    | return (← none)
  let t'3 ← (Gen.projsync.member (α := α)) properties "name"
  let Gen.projsync.Json.Str name := t'3
    | return (← none)
  let string_member := fun (key : String) => match (Gen.projsync.member (α := α)) properties key with | some (Gen.projsync.Json.Str text) => some text | _ => none
  let file_size := match (Gen.projsync.member (α := α)) properties "file_size" with | some (Gen.projsync.Json.Number _ (some size)) => size | _ => (0 : Int)
  some ({ name := name, source_id := string_member "source_id", area_of_use := string_member "area_of_use", file_size := file_size, version_added := string_member "version_added", version_removed := string_member "version_removed", geometry := (Gen.projsync.geometry_of (α := α)) ((Gen.projsync.member (α := α)) members "geometry") } : (Gen.projsync.Entry α))

@[nospecialize] def Gen.projsync.Index.parse {α : Type} [Num α] (text : String) : (Except Gen.projsync.IndexError (Gen.projsync.Index α)) := do
  let t'1 ← Except.mapError Gen.projsync.IndexError.mk ((Gen.projsync.Json.parse (α := α)) text)
  let root := t'1
  let Gen.projsync.Json.Object members := root
    | throw (Gen.projsync.IndexError.mk "no features member")
  let some features := (Gen.projsync.member (α := α)) members "features"
    | throw (Gen.projsync.IndexError.mk "no features member")
  let features'3 := match features with | Gen.projsync.Json.Array items => items | Gen.projsync.Json.Object members'2 => members'2.map (fun ((_, value) : (String × (Gen.projsync.Json α))) => value) | _ => #[]
  let entries := features'3.filterMap (Gen.projsync.entry_of (α := α))
  return ({ entries := entries } : (Gen.projsync.Index α))

@[nospecialize] def Gen.projsync.IndexError.fmt {α : Type} [Num α] (self : Gen.projsync.IndexError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ self.f0
  .ok ()
  return f

@[nospecialize] def Gen.projsync.atoi {α : Type} [Num α] (text : String) : Int :=
  (let trimmed := Rs.trimStart text; let (sign, digits) := match Rs.stripPrefix trimmed (Rs.pChar '-') with | some rest => ((-1 : Int), rest) | none => ((1 : Int), (Rs.stripPrefix trimmed (Rs.pChar '+')).getD trimmed); let number := String.ofList (Rs.takeWhileA (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.chars digits)).toList; (Option.map (fun (value : Int) => sign * value) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) number).toOption).getD (0 : Int))

@[nospecialize] def Gen.projsync.version_pair {α : Type} [Num α] (text : String) : (Option (Int × Int)) := do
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

@[nospecialize] def Gen.projsync.database_data_version {α : Type} [Num α] : (Option (Int × Int × String)) := do
  let t'1 ← ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT value FROM metadata WHERE key = 'PROJ_DATA.VERSION'" #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError String))) : (Except Gen.projdb.DbFail (Option String))).toOption.join
  let text := t'1
  let (major, minor) := ((Gen.projsync.version_pair (α := α)) text).getD ((0 : Int), (0 : Int))
  some (major, minor, text)

@[nospecialize] def Gen.projsync.DOWNLOADS {α : Type} [Num α] : Int :=
  (0 : Int)

structure Gen.projsync.DownloadError where
  url : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projsync.file_name_of {α : Type} [Num α] (url : String) : (Option String) := do
  let t'1 ← Rs.getO (Rs.split url (Rs.pChar '?')) 0
  let without_query := t'1
  let t'2 ← Rs.getO (Rs.split without_query (Rs.pAny #['/', '\\'])).reverse 0
  let name := t'2
  if (((!name.isEmpty) && (decide (name ≠ "."))) && (decide (name ≠ ".."))) then some name else none

@[nospecialize] def Gen.projsync.download {α : Type} [Num α] (target_dir : String) (url : String) : (Except Gen.projsync.DownloadError String) := do
  let failed := fun (_ : Unit) => ({ url := url } : Gen.projsync.DownloadError)
  let t'1 ← Rs.okOr ((Gen.projsync.file_name_of (α := α)) url) (failed ())
  let name := t'1
  let t'2 ← Rs.okOr ((Gen.network.http_get_validated (α := α)) url) (failed ())
  let fetched := t'2
  let t'3 ← Except.mapError (fun (_ : Gen.outside.IoError) => failed ()) ((Gen.outside.create_dir_all (α := α)) target_dir)
  let destination := Rs.pathJoin target_dir name
  let count := (Gen.projsync.DOWNLOADS (α := α) : Int)
  let temporary := Rs.pathJoin target_dir ("." ++ name ++ "." ++ (toString Rs.World.process) ++ "." ++ (toString count) ++ ".download")
  if ((Gen.outside.write (α := α)) temporary fetched.body).toOption.isNone = true then
    let u_removed := (Gen.outside.remove_file (α := α)) temporary
    throw (failed ())
  let cache := (Gen.network_cache.DiskChunkCache.open' (α := α)) (Rs.pathJoin target_dir (Gen.network_cache.DEFAULT_FILE_NAME (α := α) : String))
  match cache with
  | some cache'4 =>
    let u_forgotten := Gen.network_cache.DiskChunkCache.forget_download (α := α) cache'4 url
  | _ =>
    pure ()
  if ((Gen.outside.rename (α := α)) temporary destination).toOption.isNone = true then
    let u_removed := (Gen.outside.remove_file (α := α)) temporary
    throw (failed ())
  let props := ({ size := (if 0 ≤ (Int.ofNat fetched.body.size) ∧ (Int.ofNat fetched.body.size) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat fetched.body.size) else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int), last_checked := Gen.network_cache.unix_now (α := α), last_modified := fetched.last_modified, etag := fetched.etag } : Gen.network_cache.FileProperties)
  match cache with
  | some cache'7 =>
    let u_recorded := Gen.network_cache.DiskChunkCache.set_download_properties (α := α) cache'7 url props
  | _ =>
    pure ()
  return destination

@[nospecialize] def Gen.projsync.is_download_needed {α : Type} [Num α] (target_dir : String) (url : String) : Bool := Id.run do
  let some name := (Gen.projsync.file_name_of (α := α)) url
    | return true
  if ¬ ((Gen.outside.is_file (α := α) (Rs.pathJoin target_dir name)) = true) then
    return true
  let some cache := (Gen.network_cache.DiskChunkCache.open' (α := α)) (Rs.pathJoin target_dir (Gen.network_cache.DEFAULT_FILE_NAME (α := α) : String))
    | return true
  match Gen.network_cache.DiskChunkCache.download_properties (α := α) cache url with
  | none =>
    return true
  | some props =>
    return (Gen.network_cache.is_expired (α := α)) props (Gen.network_cache.DEFAULT_TTL_SECONDS (α := α) : Int)

structure Gen.projsync.Selection (α : Type) where
  decisions : (Array (Gen.projsync.Decision α))
  source_ids : (Array String)
  areas_of_use : (Array String)
  files : (Array String)
  found_source_id : Bool
  found_area_of_use : Bool
  found_file : Bool
deriving Inhabited

@[nospecialize] def Gen.projsync.bbox_matches {α : Type} [Num α] (geometry : (Gen.projsync.Geometry α)) (query : (Gen.projsync.Query α)) : Bool := Id.run do
  if (¬ (query.all = true)) ∧ (query.bbox.isNone = true) then
    return true
  let mut t'1 : (α × α × α × α) := default
  match geometry with
  | Gen.projsync.Geometry.Absent =>
    return query.all
  | Gen.projsync.Geometry.Unusable =>
    return false
  | Gen.projsync.Geometry.World south north =>
    if query.world_coverage = Gen.projsync.WorldCoverage.Exclude then
      return false
    if query.all = true then
      return true
    t'1 := (-(1.7976931348623157e308 : α), (1.7976931348623157e308 : α), south, north)
  | Gen.projsync.Geometry.Bounds west south east north =>
    if query.all = true then
      return true
    t'1 := (west, east, south, north)
  let (west, east, south, north) := t'1
  let some bbox := query.bbox
    | return false
  return #[(0.0 : α), (-360.0 : α), (360.0 : α)].any (fun (turn : α) => (let (west'7, east'8) := (west + turn, east + turn); match query.spatial_test with | Gen.projsync.SpatialTest.Intersects => (((decide (bbox.west < east'8)) && (decide (west'7 < bbox.east))) && (decide (bbox.south < north))) && (decide (south < bbox.north)) | Gen.projsync.SpatialTest.Contains => (((decide (west'7 ≥ bbox.west)) && (decide (south ≥ bbox.south))) && (decide (east'8 ≤ bbox.east))) && (decide (north ≤ bbox.north))))

@[nospecialize] def Gen.projsync.select {α : Type} [Num α] (index : (Gen.projsync.Index α)) (query : (Gen.projsync.Query α)) (data_version : (Option (Int × Int))) : (Gen.projsync.Selection α) := Id.run do
  let mut selection := ({ decisions := #[], source_ids := #[], areas_of_use := #[], files := #[], found_source_id := false, found_area_of_use := false, found_file := false } : (Gen.projsync.Selection α))
  let filtering := decide (query.version_filtering = Gen.projsync.VersionFiltering.Apply)
  for entry in index.entries do
    match data_version.filter (fun ((major, _) : (Int × Int)) => (decide (major > (0 : Int))) && filtering) with
    | some (major, minor) =>
      match entry.version_added with
      | some version =>
        match (Gen.projsync.version_pair (α := α)) version with
        | some (added_major, added_minor) =>
          if (major < added_major) ∨ ((major = added_major) ∧ (minor < added_minor)) then
            selection := ({ selection with decisions := selection.decisions.push (Gen.projsync.Decision.TooRecent entry version) } : (Gen.projsync.Selection α))
            continue
        | _ =>
          pure ()
      | _ =>
        pure ()
      match entry.version_removed with
      | some version =>
        match (Gen.projsync.version_pair (α := α)) version with
        | some (removed_major, removed_minor) =>
          if (major > removed_major) ∨ ((major = removed_major) ∧ (minor ≥ removed_minor)) then
            selection := ({ selection with decisions := selection.decisions.push (Gen.projsync.Decision.Removed entry version) } : (Gen.projsync.Selection α))
            continue
        | _ =>
          pure ()
      | _ =>
        pure ()
    | _ =>
      pure ()
    let t'5 := !(selection.files.contains entry.name)
    selection := ({ selection with files := Rs.setPut (some Rs.cmpS) selection.files entry.name } : (Gen.projsync.Selection α))
    let u_names := t'5
    let some source_id := entry.source_id
      | continue
    let t'7 := !(selection.source_ids.contains source_id)
    selection := ({ selection with source_ids := Rs.setPut (some Rs.cmpS) selection.source_ids source_id } : (Gen.projsync.Selection α))
    let u_sources := t'7
    let area_of_use := entry.area_of_use.getD ""
    match entry.area_of_use with
    | some area =>
      let t'9 := !(selection.areas_of_use.contains area)
      selection := ({ selection with areas_of_use := Rs.setPut (some Rs.cmpS) selection.areas_of_use area } : (Gen.projsync.Selection α))
      let u_areas := t'9
    | _ =>
      pure ()
    let matches_source := (query.all || query.source_id.isEmpty) || (Rs.contains source_id (Rs.pStr query.source_id))
    if (¬ (query.source_id.isEmpty = true)) ∧ ((Rs.contains source_id (Rs.pStr query.source_id)) = true) then
      selection := ({ selection with found_source_id := true } : (Gen.projsync.Selection α))
    let matches_area := (query.all || query.area_of_use.isEmpty) || (Rs.contains area_of_use (Rs.pStr query.area_of_use))
    if (¬ (query.area_of_use.isEmpty = true)) ∧ ((Rs.contains area_of_use (Rs.pStr query.area_of_use)) = true) then
      selection := ({ selection with found_area_of_use := true } : (Gen.projsync.Selection α))
    let matches_file := (query.all || query.file.isEmpty) || (Rs.contains entry.name (Rs.pStr query.file))
    if (¬ (query.file.isEmpty = true)) ∧ ((Rs.contains entry.name (Rs.pStr query.file)) = true) then
      selection := ({ selection with found_file := true } : (Gen.projsync.Selection α))
    let matches_bbox := (Gen.projsync.bbox_matches (α := α)) entry.geometry query
    if (((matches_file = true) ∧ (matches_source = true)) ∧ (matches_area = true)) ∧ (matches_bbox = true) then
      selection := ({ selection with decisions := selection.decisions.push (Gen.projsync.Decision.Matched entry) } : (Gen.projsync.Selection α))
  return selection

@[nospecialize] def Gen.projsync.DownloadError.url' {α : Type} [Num α] (self : Gen.projsync.DownloadError) : String :=
  self.url

@[nospecialize] def Gen.projsync.Index.entries' {α : Type} [Num α] (self : (Gen.projsync.Index α)) : (Array (Gen.projsync.Entry α)) :=
  self.entries

@[nospecialize] def Gen.projsync.Bbox.beq {α : Type} [Num α] (a b : (Gen.projsync.Bbox α)) : Bool :=
  (decide (Num.eq a.west b.west)) && (decide (Num.eq a.south b.south)) && (decide (Num.eq a.east b.east)) && (decide (Num.eq a.north b.north))

@[nospecialize] def Gen.projsync.Geometry.beq {α : Type} [Num α] (a b : (Gen.projsync.Geometry α)) : Bool :=
  match a, b with
  | .Absent , .Absent  => true
  | .Unusable , .Unusable  => true
  | .World x0 x1, .World y0 y1 => (decide (Num.eq x0 y0)) && (decide (Num.eq x1 y1))
  | .Bounds x0 x1 x2 x3, .Bounds y0 y1 y2 y3 => (decide (Num.eq x0 y0)) && (decide (Num.eq x1 y1)) && (decide (Num.eq x2 y2)) && (decide (Num.eq x3 y3))
  | _, _ => false

@[nospecialize] def Gen.projsync.Entry.beq {α : Type} [Num α] (a b : (Gen.projsync.Entry α)) : Bool :=
  (decide (a.name = b.name)) && (decide (a.source_id = b.source_id)) && (decide (a.area_of_use = b.area_of_use)) && (decide (a.file_size = b.file_size)) && (decide (a.version_added = b.version_added)) && (decide (a.version_removed = b.version_removed)) && (Gen.projsync.Geometry.beq (α := α) a.geometry b.geometry)

@[nospecialize] def Gen.projsync.Decision.beq {α : Type} [Num α] (a b : (Gen.projsync.Decision α)) : Bool :=
  match a, b with
  | .TooRecent x0 x1, .TooRecent y0 y1 => (Gen.projsync.Entry.beq (α := α) x0 y0) && (decide (x1 = y1))
  | .Removed x0 x1, .Removed y0 y1 => (Gen.projsync.Entry.beq (α := α) x0 y0) && (decide (x1 = y1))
  | .Matched x0, .Matched y0 => (Gen.projsync.Entry.beq (α := α) x0 y0)
  | _, _ => false

@[nospecialize] def Gen.projsync.DownloadError.fmt {α : Type} [Num α] (self : Gen.projsync.DownloadError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ("cannot download " ++ self.url)
  .ok ()
  return f

@[nospecialize] def Gen.projsync.Index.beq {α : Type} [Num α] (a b : (Gen.projsync.Index α)) : Bool :=
  (a.entries.size == b.entries.size && (a.entries.zip b.entries).all fun x => (Gen.projsync.Entry.beq (α := α) x.1 x.2))

@[nospecialize] def Gen.projsync.Json.beq.once {α : Type} [Num α] (rec' : ∀ (a b : (Gen.projsync.Json α)), _root_.Bool) (a b : (Gen.projsync.Json α)) : _root_.Bool :=
  match a, b with
  | .Null , .Null  => true
  | .Bool , .Bool  => true
  | .Number x0 x1, .Number y0 y1 => (decide (Num.eq x0 y0)) && (decide (x1 = y1))
  | .Str x0, .Str y0 => (decide (x0 = y0))
  | .Array x0, .Array y0 => (x0.size == y0.size && (x0.zip y0).all fun x => (rec' x.1 x.2))
  | .Object x0, .Object y0 => (x0.size == y0.size && (x0.zip y0).all fun x => ((decide (x.1.1 = x.2.1)) && (rec' x.1.2 x.2.2)))
  | _, _ => false

@[nospecialize] def Gen.projsync.Json.beq.deep {α : Type} [Num α] (n : Nat) : ∀ (a b : (Gen.projsync.Json α)), _root_.Bool :=
  match n with
  | 0 => fun a b => default
  | n + 1 => fun a b => Gen.projsync.Json.beq.once (α := α) (Gen.projsync.Json.beq.deep (α := α) n) a b

@[nospecialize] def Gen.projsync.Json.beq {α : Type} [Num α] (a b : (Gen.projsync.Json α)) : _root_.Bool :=
  Gen.projsync.Json.beq.once (α := α) (Gen.projsync.Json.beq.deep (α := α) Rs.loopFuel) a b

@[nospecialize] def Gen.projsync.Query.beq {α : Type} [Num α] (a b : (Gen.projsync.Query α)) : Bool :=
  (decide (a.source_id = b.source_id)) && (decide (a.area_of_use = b.area_of_use)) && (decide (a.file = b.file)) && (match a.bbox, b.bbox with | some x, some y => (Gen.projsync.Bbox.beq (α := α) x y) | none, none => true | _, _ => false) && (decide (a.all = b.all)) && (decide (a.spatial_test = b.spatial_test)) && (decide (a.world_coverage = b.world_coverage)) && (decide (a.version_filtering = b.version_filtering))

@[nospecialize] def Gen.projsync.Selection.beq {α : Type} [Num α] (a b : (Gen.projsync.Selection α)) : Bool :=
  (a.decisions.size == b.decisions.size && (a.decisions.zip b.decisions).all fun x => (Gen.projsync.Decision.beq (α := α) x.1 x.2)) && (decide (a.source_ids = b.source_ids)) && (decide (a.areas_of_use = b.areas_of_use)) && (decide (a.files = b.files)) && (decide (a.found_source_id = b.found_source_id)) && (decide (a.found_area_of_use = b.found_area_of_use)) && (decide (a.found_file = b.found_file))

end ProjModel
