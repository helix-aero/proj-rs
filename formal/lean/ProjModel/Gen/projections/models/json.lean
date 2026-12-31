-- Written by formal/extract from src/projections/models/json.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.models.json.Value (α : Type) where
  | Null
  | Bool (f0 : _root_.Bool)
  | Number (f0 : α)
  | String (f0 : _root_.String)
  | Array (f0 : (_root_.Array (Gen.projections.models.json.Value α)))
  | Object (f0 : (_root_.Array (_root_.String × (Gen.projections.models.json.Value α))))

instance Gen.projections.models.json.Value.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.projections.models.json.Value α) := ⟨.Null⟩

@[nospecialize] def Gen.projections.models.json.Value.as_array {α : Type} [Num α] (self : (Gen.projections.models.json.Value α)) : (Option (_root_.Array (Gen.projections.models.json.Value α))) :=
  match self with | Gen.projections.models.json.Value.Array items => some items | _ => none

@[nospecialize] def Gen.projections.models.json.Value.as_object {α : Type} [Num α] (self : (Gen.projections.models.json.Value α)) : (Option (_root_.Array (_root_.String × (Gen.projections.models.json.Value α)))) :=
  match self with | Gen.projections.models.json.Value.Object map => some map | _ => none

@[nospecialize] def Gen.projections.models.json.Value.as_str {α : Type} [Num α] (self : (Gen.projections.models.json.Value α)) : (Option _root_.String) :=
  match self with | Gen.projections.models.json.Value.String text => some text | _ => none

@[nospecialize] def Gen.projections.models.json.Value.as_f64 {α : Type} [Num α] (self : (Gen.projections.models.json.Value α)) : (Option α) :=
  match self with | Gen.projections.models.json.Value.Number value => some value | _ => none

structure Gen.projections.models.json.Parser where
  bytes : (Array Int)
  index : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.models.json.Parser.skip {α : Type} [Num α] (self : Gen.projections.models.json.Parser) : Gen.projections.models.json.Parser := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (byte : Int) => decide ((byte = (32 : Int)) ∨ (byte = (9 : Int)) ∨ (byte = (10 : Int)) ∨ (byte = (13 : Int)))) (Rs.getO self.bytes self.index)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
  return self

@[nospecialize] def Gen.projections.models.json.MAX_DEPTH {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.projections.models.json.Parser.peek {α : Type} [Num α] (self : Gen.projections.models.json.Parser) : ((Option Int) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let t'2 := Gen.projections.models.json.Parser.skip (α := α) self
  self := t'2
  return (Rs.getO self.bytes self.index, self)

@[nospecialize] def Gen.projections.models.json.Parser.eat {α : Type} [Num α] (self : Gen.projections.models.json.Parser) (expected : Int) : ((Option Unit) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let (t'1, t'2) := Gen.projections.models.json.Parser.peek (α := α) self
  self := t'2
  let some t'3 := t'1
    | return (none, self)
  if t'3 = expected then
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    return (some (), self)
  else
    return (none, self)

@[nospecialize] def Gen.projections.models.json.Parser.literal {α : Type} [Num α] (self : Gen.projections.models.json.Parser) (text : (Array Int)) (value : (Gen.projections.models.json.Value α)) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let t'2 := Gen.projections.models.json.Parser.skip (α := α) self
  self := t'2
  let some t'3 := if self.index ≤ (Int.ofNat self.bytes.size) ∧ (Int.ofNat self.bytes.size) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.index (Int.ofNat self.bytes.size)) else none
    | return (none, self)
  if (text.toList.isPrefixOf t'3.toList) = true then
    self := ({ self with index := self.index + (Int.ofNat text.size) } : Gen.projections.models.json.Parser)
    return (some value, self)
  else
    return (none, self)

@[nospecialize] def Gen.projections.models.json.Parser.number {α : Type} [Num α] (self : Gen.projections.models.json.Parser) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let t'2 := Gen.projections.models.json.Parser.skip (α := α) self
  self := t'2
  let start := self.index
  if (Rs.getO self.bytes self.index) = (some (45 : Int)) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
  let digits := self.index
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
  if self.index = digits then
    return (none, self)
  if (Rs.getO self.bytes self.index) = (some (46 : Int)) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    let fraction := self.index
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
      self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    if self.index = fraction then
      return (none, self)
  if (match Rs.getO self.bytes self.index with | some 101 | some 69 => true | _ => false) = true then
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    if (match Rs.getO self.bytes self.index with | some 43 | some 45 => true | _ => false) = true then
      self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    let exp := self.index
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
      self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    if self.index = exp then
      return (none, self)
  let some t'3 := if start ≤ self.index ∧ self.index ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes start self.index) else none
    | return (none, self)
  let some t'4 := (Rs.fromUtf8 t'3).toOption
    | return (none, self)
  let text := t'4
  let some t'5 := (Rs.parseF text : Except Unit α).toOption
    | return (none, self)
  let value := t'5
  if (Num.isFinite value) = true then
    return (some (Gen.projections.models.json.Value.Number value), self)
  else
    return (none, self)

@[nospecialize] def Gen.projections.models.json.sequence_len {α : Type} [Num α] (first : Int) : Int :=
  (let t'1 := first; (let part__2 := t'1; if ((0 : Int) ≤ part__2 ∧ part__2 ≤ (127 : Int)) then (1 : Int) else (let part__3 := t'1; if ((128 : Int) ≤ part__3 ∧ part__3 ≤ (223 : Int)) then (2 : Int) else (let part__4 := t'1; if ((224 : Int) ≤ part__4 ∧ part__4 ≤ (239 : Int)) then (3 : Int) else (match t'1 with | _ => (4 : Int))))))

@[nospecialize] def Gen.projections.models.json.Parser.string {α : Type} [Num α] (self : Gen.projections.models.json.Parser) : ((Option String) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let (t'1, t'2) := Gen.projections.models.json.Parser.eat (α := α) self (34 : Int)
  self := t'2
  let some t'3 := t'1
    | return (none, self)
  let mut out : String := ""
  for _ in [0:Rs.loopFuel] do
    let some t'4 := Rs.getO self.bytes self.index
      | return (none, self)
    let byte := t'4
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    let t'5 := byte
    match t'5 with
    | 34 =>
      return (some out, self)
    | 92 =>
      let some t'8 := Rs.getO self.bytes self.index
        | return (none, self)
      let escaped := t'8
      self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
      match escaped with
      | 34 | 92 | 47 =>
        out := out.push (Char.ofNat escaped.toNat)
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
        let some t'16 := (if self.index ≤ (self.index + (4 : Int)) ∧ (self.index + (4 : Int)) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.index (self.index + (4 : Int))) else none).filter (fun (digits : (Array Int)) => digits.all (fun (x__ : Int) => Rs.isHex x__))
          | return (none, self)
        let hex := t'16
        self := ({ self with index := self.index + (4 : Int) } : Gen.projections.models.json.Parser)
        let some t'17 := (Rs.fromUtf8 hex).toOption
          | return (none, self)
        let text := t'17
        let some t'18 := (Rs.parseRadix 0 (2 ^ 32 - 1) text (16 : Int)).toOption
          | return (none, self)
        let code := t'18
        let some t'19 := Rs.charOf code
          | return (none, self)
        out := out.push t'19
      | _ =>
        return (none, self)
    | _ =>
      let part__22 := t'5
      if ((32 : Int) ≤ part__22 ∧ part__22 ≤ (126 : Int)) then
        out := out.push (Char.ofNat byte.toNat)
      else
        match t'5 with
        | _ =>
          let start := self.index - (1 : Int)
          let some t'24 := if start ≤ (start + ((Gen.projections.models.json.sequence_len (α := α)) byte)) ∧ (start + ((Gen.projections.models.json.sequence_len (α := α)) byte)) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes start (start + ((Gen.projections.models.json.sequence_len (α := α)) byte))) else none
            | return (none, self)
          let sequence := t'24
          let some t'25 := (Rs.fromUtf8 sequence).toOption
            | return (none, self)
          let some t'26 := Rs.getO (Rs.chars t'25) 0
            | return (none, self)
          let ch := t'26
          if ((ch = '"') ∨ (ch = '\\')) ∨ ((Rs.cp ch) < (32 : Int)) then
            return (none, self)
          out := out.push ch
          self := ({ self with index := start + (Int.ofNat sequence.size) } : Gen.projections.models.json.Parser)
  return default

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.projections.models.json.Parser.array.Cycle (α : Type) [Num α] where
  projections_models_json_Parser_array : ∀ (self : Gen.projections.models.json.Parser) (depth : Int), ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser)
  projections_models_json_Parser_object : ∀ (self : Gen.projections.models.json.Parser) (depth : Int), ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser)
  projections_models_json_Parser_value : ∀ (self : Gen.projections.models.json.Parser) (depth : Int), ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser)

@[nospecialize] def Gen.projections.models.json.Parser.array.once {α : Type} [Num α] (rec' : Unit → Gen.projections.models.json.Parser.array.Cycle α) (self : Gen.projections.models.json.Parser) (depth : Int) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let (t'1, t'2) := Gen.projections.models.json.Parser.eat (α := α) self (91 : Int)
  self := t'2
  let some t'3 := t'1
    | return (none, self)
  let mut items : (Array (Gen.projections.models.json.Value α)) := #[]
  let (t'4, t'5) := Gen.projections.models.json.Parser.peek (α := α) self
  self := t'5
  let some t'6 := t'4
    | return (none, self)
  if t'6 = (93 : Int) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    return (some (Gen.projections.models.json.Value.Array items), self)
  for _ in [0:Rs.loopFuel] do
    let (t'7, t'8) := (rec' ()).projections_models_json_Parser_value self (depth + (1 : Int))
    self := t'8
    let some t'9 := t'7
      | return (none, self)
    items := items.push t'9
    let (t'10, t'11) := Gen.projections.models.json.Parser.peek (α := α) self
    self := t'11
    let some t'12 := t'10
      | return (none, self)
    match t'12 with
    | 44 =>
      self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    | 93 =>
      self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
      return (some (Gen.projections.models.json.Value.Array items), self)
    | _ =>
      return (none, self)
  return default

@[nospecialize] def Gen.projections.models.json.Parser.object.once {α : Type} [Num α] (rec' : Unit → Gen.projections.models.json.Parser.array.Cycle α) (self : Gen.projections.models.json.Parser) (depth : Int) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let (t'1, t'2) := Gen.projections.models.json.Parser.eat (α := α) self (123 : Int)
  self := t'2
  let some t'3 := t'1
    | return (none, self)
  let mut map : (Array (String × (Gen.projections.models.json.Value α))) := #[]
  let (t'4, t'5) := Gen.projections.models.json.Parser.peek (α := α) self
  self := t'5
  let some t'6 := t'4
    | return (none, self)
  if t'6 = (125 : Int) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    return (some (Gen.projections.models.json.Value.Object map), self)
  for _ in [0:Rs.loopFuel] do
    let (t'7, t'8) := Gen.projections.models.json.Parser.string (α := α) self
    self := t'8
    let some t'9 := t'7
      | return (none, self)
    let key := t'9
    let (t'10, t'11) := Gen.projections.models.json.Parser.eat (α := α) self (58 : Int)
    self := t'11
    let some t'12 := t'10
      | return (none, self)
    let (t'13, t'14) := (rec' ()).projections_models_json_Parser_value self (depth + (1 : Int))
    self := t'14
    let some t'15 := t'13
      | return (none, self)
    let value := t'15
    let t'16 := Rs.mapGet map key
    map := Rs.mapPut (some Rs.cmpS) map key value
    let (t'17, t'18) := Gen.projections.models.json.Parser.peek (α := α) self
    self := t'18
    let some t'19 := t'17
      | return (none, self)
    match t'19 with
    | 44 =>
      self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    | 125 =>
      self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
      return (some (Gen.projections.models.json.Value.Object map), self)
    | _ =>
      return (none, self)
  return default

@[nospecialize] def Gen.projections.models.json.Parser.value.once {α : Type} [Num α] (rec' : Unit → Gen.projections.models.json.Parser.array.Cycle α) (self : Gen.projections.models.json.Parser) (depth : Int) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  if depth > (Gen.projections.models.json.MAX_DEPTH (α := α) : Int) then
    return (none, self)
  let (t'1, t'2) := Gen.projections.models.json.Parser.peek (α := α) self
  self := t'2
  let some t'3 := t'1
    | return (none, self)
  let t'4 := t'3
  match t'4 with
  | 110 =>
    let (t'5, t'6) := Gen.projections.models.json.Parser.literal (α := α) self #[(110 : Int), (117 : Int), (108 : Int), (108 : Int)] Gen.projections.models.json.Value.Null
    self := t'6
    return (t'5, self)
  | 116 =>
    let (t'7, t'8) := Gen.projections.models.json.Parser.literal (α := α) self #[(116 : Int), (114 : Int), (117 : Int), (101 : Int)] (Gen.projections.models.json.Value.Bool true)
    self := t'8
    return (t'7, self)
  | 102 =>
    let (t'9, t'10) := Gen.projections.models.json.Parser.literal (α := α) self #[(102 : Int), (97 : Int), (108 : Int), (115 : Int), (101 : Int)] (Gen.projections.models.json.Value.Bool false)
    self := t'10
    return (t'9, self)
  | 34 =>
    let (t'11, t'12) := Gen.projections.models.json.Parser.string (α := α) self
    self := t'12
    return (Option.map Gen.projections.models.json.Value.String t'11, self)
  | 91 =>
    let (t'13, t'14) := (rec' ()).projections_models_json_Parser_array self depth
    self := t'14
    return (t'13, self)
  | 123 =>
    let (t'15, t'16) := (rec' ()).projections_models_json_Parser_object self depth
    self := t'16
    return (t'15, self)
  | _ =>
    let part__18 := t'4
    if ((part__18 = (45 : Int)) ∨ ((48 : Int) ≤ part__18 ∧ part__18 ≤ (57 : Int))) then
      let (t'19, t'20) := Gen.projections.models.json.Parser.number (α := α) self
      self := t'20
      return (t'19, self)
    else
      match t'4 with
      | _ =>
        return (none, self)

@[nospecialize] def Gen.projections.models.json.Parser.array.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.projections.models.json.Parser.array.Cycle α :=
  match n with
  | 0 => fun _ => {
      projections_models_json_Parser_array := fun self depth => default
      projections_models_json_Parser_object := fun self depth => default
      projections_models_json_Parser_value := fun self depth => default
    }
  | n + 1 => fun _ => {
      projections_models_json_Parser_array := fun self depth => Gen.projections.models.json.Parser.array.once (α := α) (Gen.projections.models.json.Parser.array.deep (α := α) n) self depth
      projections_models_json_Parser_object := fun self depth => Gen.projections.models.json.Parser.object.once (α := α) (Gen.projections.models.json.Parser.array.deep (α := α) n) self depth
      projections_models_json_Parser_value := fun self depth => Gen.projections.models.json.Parser.value.once (α := α) (Gen.projections.models.json.Parser.array.deep (α := α) n) self depth
    }

@[nospecialize] def Gen.projections.models.json.Parser.array {α : Type} [Num α] (self : Gen.projections.models.json.Parser) (depth : Int) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) :=
  Gen.projections.models.json.Parser.array.once (α := α) (Gen.projections.models.json.Parser.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.projections.models.json.Parser.object {α : Type} [Num α] (self : Gen.projections.models.json.Parser) (depth : Int) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) :=
  Gen.projections.models.json.Parser.object.once (α := α) (Gen.projections.models.json.Parser.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.projections.models.json.Parser.value {α : Type} [Num α] (self : Gen.projections.models.json.Parser) (depth : Int) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) :=
  Gen.projections.models.json.Parser.value.once (α := α) (Gen.projections.models.json.Parser.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.projections.models.json.parse {α : Type} [Num α] (text : String) : (Option (Gen.projections.models.json.Value α)) := do
  let mut parser := ({ bytes := Rs.bytes text, index := (0 : Int) } : Gen.projections.models.json.Parser)
  if (#[(239 : Int), (187 : Int), (191 : Int)].toList.isPrefixOf parser.bytes.toList) = true then
    parser := ({ parser with index := (3 : Int) } : Gen.projections.models.json.Parser)
  let (t'1, t'2) := Gen.projections.models.json.Parser.value (α := α) parser (0 : Int)
  parser := t'2
  let some t'3 := t'1
    | none
  let value := t'3
  let t'5 := Gen.projections.models.json.Parser.skip (α := α) parser
  parser := t'5
  if parser.index ≠ (Int.ofNat parser.bytes.size) then
    return (← none)
  some value

@[nospecialize] def Gen.projections.models.json.arr {α : Type} [Num α] (map : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Option (Array (Gen.projections.models.json.Value α))) := do
  let t'1 ← Rs.mapGet map key
  Gen.projections.models.json.Value.as_array (α := α) t'1

@[nospecialize] def Gen.projections.models.json.req_str {α : Type} [Num α] (map : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Option String) := do
  let t'1 ← Rs.mapGet map key
  Gen.projections.models.json.Value.as_str (α := α) t'1

@[nospecialize] def Gen.projections.models.json.opt_str {α : Type} [Num α] (map : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Option String) :=
  (Rs.mapGet map key).bind (Gen.projections.models.json.Value.as_str (α := α))

end ProjModel
