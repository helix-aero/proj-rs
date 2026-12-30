-- Written by formal/extract from src/crs_text.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

mutual

structure Gen.crs_text.Object (α : Type) where
  f0 : (Array (String × (Gen.crs_text.Value α)))

inductive Gen.crs_text.Value (α : Type) where
  | Null
  | Bool (f0 : _root_.Bool)
  | Number (f0 : α)
  | String (f0 : _root_.String)
  | Array (f0 : (_root_.Array (Gen.crs_text.Value α)))
  | Object (f0 : (Gen.crs_text.Object α))

end

instance Gen.crs_text.Object.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.crs_text.Object α) := ⟨⟨default⟩⟩
instance Gen.crs_text.Value.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.crs_text.Value α) := ⟨.Null⟩

@[nospecialize] def Gen.crs_text.Value.as_object {α : Type} [Num α] (self : (Gen.crs_text.Value α)) : (Option (Gen.crs_text.Object α)) :=
  match self with | Gen.crs_text.Value.Object object => some object | _ => none

structure Gen.crs_text.JsonParser where
  bytes : (Array Int)
  index : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.crs_text.JsonParser.skip {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : Gen.crs_text.JsonParser := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isAsciiWs x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
  return self

@[nospecialize] def Gen.crs_text.JsonParser.peek {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : ((Option Int) × Gen.crs_text.JsonParser) := Id.run do
  let mut self := self
  let t'2 := Gen.crs_text.JsonParser.skip (α := α) self
  self := t'2
  return (Rs.getO self.bytes self.index, self)

@[nospecialize] def Gen.crs_text.JsonParser.eat {α : Type} [Num α] (self : Gen.crs_text.JsonParser) (expected : Int) : (Except String Gen.crs_text.JsonParser) := do
  let mut self := self
  let (t'1, t'2) := Gen.crs_text.JsonParser.peek (α := α) self
  self := t'2
  if t'1 = (some expected) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    return self
  else
    throw "PROJJSON syntax is not valid"

@[nospecialize] def Gen.crs_text.JsonParser.literal {α : Type} [Num α] (self : Gen.crs_text.JsonParser) (text : (Array Int)) (value : (Gen.crs_text.Value α)) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) := do
  let mut self := self
  let t'2 := Gen.crs_text.JsonParser.skip (α := α) self
  self := t'2
  if ((Option.map (fun (rest : (Array Int)) => text.toList.isPrefixOf rest.toList) (if self.index ≤ (Int.ofNat self.bytes.size) ∧ (Int.ofNat self.bytes.size) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.index (Int.ofNat self.bytes.size)) else none)).getD false) = true then
    self := ({ self with index := self.index + (Int.ofNat text.size) } : Gen.crs_text.JsonParser)
    return (value, self)
  else
    throw "PROJJSON literal is not valid"

@[nospecialize] def Gen.crs_text.JsonParser.number {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) := do
  let mut self := self
  let t'2 := Gen.crs_text.JsonParser.skip (α := α) self
  self := t'2
  let start := self.index
  if (Rs.getO self.bytes self.index) = (some (45 : Int)) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
  let digits := self.index
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
  if self.index = digits then
    throw "PROJJSON number is empty"
  if (Rs.getO self.bytes self.index) = (some (46 : Int)) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    let fraction := self.index
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    if self.index = fraction then
      throw "PROJJSON number is empty"
  if (match Rs.getO self.bytes self.index with | some 101 | some 69 => true | _ => false) = true then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    if (match Rs.getO self.bytes self.index with | some 43 | some 45 => true | _ => false) = true then
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    let exp := self.index
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    if self.index = exp then
      throw "PROJJSON number is empty"
  let t'3 ← Except.mapError (fun (_ : Unit) => "PROJJSON number is not UTF-8") (Rs.fromUtf8 (Rs.slice self.bytes start self.index))
  let text := t'3
  let t'4 ← Rs.okOr ((Rs.parseF text : Except Unit α).toOption.filter (fun (number : α) => Num.isFinite number)) "PROJJSON number is not finite"
  let value := t'4
  return (Gen.crs_text.Value.Number value, self)

@[nospecialize] def Gen.crs_text.JsonParser.hex4 {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : (Except String (Int × Gen.crs_text.JsonParser)) := do
  let mut self := self
  let t'1 ← Rs.okOr ((if self.index ≤ (self.index + (4 : Int)) ∧ (self.index + (4 : Int)) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.index (self.index + (4 : Int))) else none).filter (fun (digits : (Array Int)) => digits.all (fun (x__ : Int) => Rs.isHex x__))) "PROJJSON string escape is not four digits"
  let digits := t'1
  let t'2 ← Except.mapError (fun (_ : Unit) => "PROJJSON string escape is not hex") (Rs.fromUtf8 digits)
  let text := t'2
  let t'3 ← Except.mapError (fun (_ : Unit) => "PROJJSON string escape is not hex") (Rs.parseRadix 0 (2 ^ 32 - 1) text (16 : Int))
  let value := t'3
  self := ({ self with index := self.index + (4 : Int) } : Gen.crs_text.JsonParser)
  return (value, self)

@[nospecialize] def Gen.crs_text.JsonParser.unicode_escape {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : (Except String (Char × Gen.crs_text.JsonParser)) := do
  let mut self := self
  let (t'1, t'2) ← Gen.crs_text.JsonParser.hex4 (α := α) self
  self := t'2
  let first := t'1
  let mut t'3 : Int := default
  if (decide ((55296 : Int) ≤ first) && decide (first < (56320 : Int))) = true then
    if (if self.index ≤ (self.index + (2 : Int)) ∧ (self.index + (2 : Int)) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.index (self.index + (2 : Int))) else none) ≠ (some #[(92 : Int), (117 : Int)]) then
      throw "PROJJSON string escape is a lone surrogate"
    self := ({ self with index := self.index + (2 : Int) } : Gen.crs_text.JsonParser)
    let (t'4, t'5) ← Gen.crs_text.JsonParser.hex4 (α := α) self
    self := t'5
    let second := t'4
    if ¬ ((decide ((56320 : Int) ≤ second) && decide (second < (57344 : Int))) = true) then
      throw "PROJJSON string escape is a lone surrogate"
    t'3 := ((65536 : Int) + (Rs.shl (first - (55296 : Int)) (10 : Int))) + (second - (56320 : Int))
  else
    t'3 := first
  let code := t'3
  let t'6 ← Rs.okOr (Rs.charOf code) "PROJJSON string escape is not a character"
  return (t'6, self)

@[nospecialize] def Gen.crs_text.JsonParser.string {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : (Except String (String × Gen.crs_text.JsonParser)) := do
  let mut self := self
  let t'2 ← Gen.crs_text.JsonParser.eat (α := α) self (34 : Int)
  self := t'2
  let mut out : String := ""
  for _ in [0:Rs.loopFuel] do
    let t'3 ← Rs.okOr (Rs.getO self.bytes self.index) "PROJJSON string is not closed"
    let byte := t'3
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    let t'4 := byte
    match t'4 with
    | 34 =>
      return (out, self)
    | 92 =>
      let t'7 ← Rs.okOr (Rs.getO self.bytes self.index) "PROJJSON string is not closed"
      let escaped := t'7
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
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
        let (t'15, t'16) ← Gen.crs_text.JsonParser.unicode_escape (α := α) self
        self := t'16
        out := out.push t'15
      | _ =>
        throw "PROJJSON string escape is not valid"
    | _ =>
      let part__19 := t'4
      if ((0 : Int) ≤ part__19 ∧ part__19 ≤ (31 : Int)) then
        throw "PROJJSON string has a control character"
      else
        let part__20 := t'4
        if ((32 : Int) ≤ part__20 ∧ part__20 ≤ (126 : Int)) then
          out := out.push (Char.ofNat byte.toNat)
        else
          match t'4 with
          | _ =>
            self := ({ self with index := self.index - (1 : Int) } : Gen.crs_text.JsonParser)
            let t'22 ← Rs.okOr (if self.index ≤ (Int.ofNat self.bytes.size) ∧ (Int.ofNat self.bytes.size) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.index (Int.ofNat self.bytes.size)) else none) "PROJJSON string is not closed"
            let t'23 ← Except.mapError (fun (_ : Unit) => "PROJJSON string is not UTF-8") (Rs.fromUtf8 t'22)
            let rest := t'23
            let t'24 ← Rs.okOr (Rs.getO (Rs.chars rest) 0) "PROJJSON string is not closed"
            let ch := t'24
            out := out.push ch
            self := ({ self with index := self.index + (Int.ofNat ch.utf8Size) } : Gen.crs_text.JsonParser)
  throw default

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.crs_text.JsonParser.array.Cycle (α : Type) [Num α] where
  crs_text_JsonParser_array : ∀ (self : Gen.crs_text.JsonParser) (depth : Int), (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser))
  crs_text_JsonParser_object : ∀ (self : Gen.crs_text.JsonParser) (depth : Int), (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser))
  crs_text_JsonParser_value : ∀ (self : Gen.crs_text.JsonParser) (depth : Int), (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser))

@[nospecialize] def Gen.crs_text.JsonParser.array.once {α : Type} [Num α] (rec' : Unit → Gen.crs_text.JsonParser.array.Cycle α) (self : Gen.crs_text.JsonParser) (depth : Int) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) := do
  let mut self := self
  let t'2 ← Gen.crs_text.JsonParser.eat (α := α) self (91 : Int)
  self := t'2
  let mut items : (Array (Gen.crs_text.Value α)) := #[]
  let (t'3, t'4) := Gen.crs_text.JsonParser.peek (α := α) self
  self := t'4
  if t'3 = (some (93 : Int)) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    return (Gen.crs_text.Value.Array items, self)
  for _ in [0:Rs.loopFuel] do
    let (t'5, t'6) ← (rec' ()).crs_text_JsonParser_value self (depth + (1 : Int))
    self := t'6
    items := items.push t'5
    let (t'7, t'8) := Gen.crs_text.JsonParser.peek (α := α) self
    self := t'8
    match t'7 with
    | some 44 =>
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    | some 93 =>
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
      break
    | _ =>
      throw "PROJJSON array is not closed"
  return (Gen.crs_text.Value.Array items, self)

@[nospecialize] def Gen.crs_text.JsonParser.object.once {α : Type} [Num α] (rec' : Unit → Gen.crs_text.JsonParser.array.Cycle α) (self : Gen.crs_text.JsonParser) (depth : Int) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) := do
  let mut self := self
  let t'2 ← Gen.crs_text.JsonParser.eat (α := α) self (123 : Int)
  self := t'2
  let mut pairs : (Array (String × (Gen.crs_text.Value α))) := #[]
  let (t'3, t'4) := Gen.crs_text.JsonParser.peek (α := α) self
  self := t'4
  if t'3 = (some (125 : Int)) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    return (Gen.crs_text.Value.Object (Gen.crs_text.Object.mk pairs), self)
  for _ in [0:Rs.loopFuel] do
    let (t'5, t'6) ← Gen.crs_text.JsonParser.string (α := α) self
    self := t'6
    let key := t'5
    let t'8 ← Gen.crs_text.JsonParser.eat (α := α) self (58 : Int)
    self := t'8
    let (t'9, t'10) ← (rec' ()).crs_text_JsonParser_value self (depth + (1 : Int))
    self := t'10
    let value := t'9
    pairs := pairs.push (key, value)
    let (t'11, t'12) := Gen.crs_text.JsonParser.peek (α := α) self
    self := t'12
    match t'11 with
    | some 44 =>
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    | some 125 =>
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
      break
    | _ =>
      throw "PROJJSON object is not closed"
  return (Gen.crs_text.Value.Object (Gen.crs_text.Object.mk pairs), self)

@[nospecialize] def Gen.crs_text.JsonParser.value.once {α : Type} [Num α] (rec' : Unit → Gen.crs_text.JsonParser.array.Cycle α) (self : Gen.crs_text.JsonParser) (depth : Int) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) := do
  let mut self := self
  if depth > (32 : Int) then
    throw "PROJJSON is too deep"
  let (t'1, t'2) := Gen.crs_text.JsonParser.peek (α := α) self
  self := t'2
  let t'3 := t'1
  match t'3 with
  | some 123 =>
    let t'7 := (rec' ()).crs_text_JsonParser_object self depth
    match t'7 with
    | .ok (t'5, t'6) =>
      self := t'6
    | .error _ => pure ()
    let t'8 ← Except.map (fun x => x.1) t'7
    return (t'8, self)
  | some 91 =>
    let t'12 := (rec' ()).crs_text_JsonParser_array self depth
    match t'12 with
    | .ok (t'10, t'11) =>
      self := t'11
    | .error _ => pure ()
    let t'13 ← Except.map (fun x => x.1) t'12
    return (t'13, self)
  | some 34 =>
    let (t'15, t'16) ← Gen.crs_text.JsonParser.string (α := α) self
    self := t'16
    return (Gen.crs_text.Value.String t'15, self)
  | some 116 =>
    let t'20 := Gen.crs_text.JsonParser.literal (α := α) self #[(116 : Int), (114 : Int), (117 : Int), (101 : Int)] (Gen.crs_text.Value.Bool true)
    match t'20 with
    | .ok (t'18, t'19) =>
      self := t'19
    | .error _ => pure ()
    let t'21 ← Except.map (fun x => x.1) t'20
    return (t'21, self)
  | some 102 =>
    let t'25 := Gen.crs_text.JsonParser.literal (α := α) self #[(102 : Int), (97 : Int), (108 : Int), (115 : Int), (101 : Int)] (Gen.crs_text.Value.Bool false)
    match t'25 with
    | .ok (t'23, t'24) =>
      self := t'24
    | .error _ => pure ()
    let t'26 ← Except.map (fun x => x.1) t'25
    return (t'26, self)
  | some 110 =>
    let t'30 := Gen.crs_text.JsonParser.literal (α := α) self #[(110 : Int), (117 : Int), (108 : Int), (108 : Int)] Gen.crs_text.Value.Null
    match t'30 with
    | .ok (t'28, t'29) =>
      self := t'29
    | .error _ => pure ()
    let t'31 ← Except.map (fun x => x.1) t'30
    return (t'31, self)
  | some part__32 =>
    if ((part__32 = (45 : Int)) ∨ ((48 : Int) ≤ part__32 ∧ part__32 ≤ (57 : Int))) then
      let t'36 := Gen.crs_text.JsonParser.number (α := α) self
      match t'36 with
      | .ok (t'34, t'35) =>
        self := t'35
      | .error _ => pure ()
      let t'37 ← Except.map (fun x => x.1) t'36
      return (t'37, self)
    else
      match t'3 with
      | _ =>
        throw "PROJJSON value is not valid"
  | _ =>
    match t'3 with
    | _ =>
      throw "PROJJSON value is not valid"

@[nospecialize] def Gen.crs_text.JsonParser.array.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.crs_text.JsonParser.array.Cycle α :=
  match n with
  | 0 => fun _ => {
      crs_text_JsonParser_array := fun self depth => default
      crs_text_JsonParser_object := fun self depth => default
      crs_text_JsonParser_value := fun self depth => default
    }
  | n + 1 => fun _ => {
      crs_text_JsonParser_array := fun self depth => Gen.crs_text.JsonParser.array.once (α := α) (Gen.crs_text.JsonParser.array.deep (α := α) n) self depth
      crs_text_JsonParser_object := fun self depth => Gen.crs_text.JsonParser.object.once (α := α) (Gen.crs_text.JsonParser.array.deep (α := α) n) self depth
      crs_text_JsonParser_value := fun self depth => Gen.crs_text.JsonParser.value.once (α := α) (Gen.crs_text.JsonParser.array.deep (α := α) n) self depth
    }

@[nospecialize] def Gen.crs_text.JsonParser.array {α : Type} [Num α] (self : Gen.crs_text.JsonParser) (depth : Int) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) :=
  Gen.crs_text.JsonParser.array.once (α := α) (Gen.crs_text.JsonParser.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.crs_text.JsonParser.object {α : Type} [Num α] (self : Gen.crs_text.JsonParser) (depth : Int) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) :=
  Gen.crs_text.JsonParser.object.once (α := α) (Gen.crs_text.JsonParser.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.crs_text.JsonParser.value {α : Type} [Num α] (self : Gen.crs_text.JsonParser) (depth : Int) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) :=
  Gen.crs_text.JsonParser.value.once (α := α) (Gen.crs_text.JsonParser.array.deep (α := α) Rs.loopFuel) self depth

@[nospecialize] def Gen.crs_text.parse_json {α : Type} [Num α] (text : String) : (Except String (Gen.crs_text.Value α)) := do
  let mut parser := ({ bytes := Rs.bytes text, index := (0 : Int) } : Gen.crs_text.JsonParser)
  let (t'1, t'2) ← Gen.crs_text.JsonParser.value (α := α) parser (0 : Int)
  parser := t'2
  let value := t'1
  let t'4 := Gen.crs_text.JsonParser.skip (α := α) parser
  parser := t'4
  if parser.index ≠ (Int.ofNat parser.bytes.size) then
    throw "PROJJSON has trailing text"
  return value

@[nospecialize] def Gen.crs_text.Object.get {α : Type} [Num α] (self : (Gen.crs_text.Object α)) (key : String) : (Option (Gen.crs_text.Value α)) :=
  Option.map (fun ((_, value) : (String × (Gen.crs_text.Value α))) => value) (self.f0.find? (fun ((name, _) : (String × (Gen.crs_text.Value α))) => decide (name = key)))

@[nospecialize] def Gen.crs_text.Value.as_f64 {α : Type} [Num α] (self : (Gen.crs_text.Value α)) : (Option α) :=
  match self with | Gen.crs_text.Value.Number value => some value | Gen.crs_text.Value.String text => (Rs.parseF text : Except Unit α).toOption | _ => none

@[nospecialize] def Gen.crs_text.Value.as_array {α : Type} [Num α] (self : (Gen.crs_text.Value α)) : (Option (_root_.Array (Gen.crs_text.Value α))) :=
  match self with | Gen.crs_text.Value.Array items => some items | _ => none

@[nospecialize] def Gen.crs_text.Value.as_str {α : Type} [Num α] (self : (Gen.crs_text.Value α)) : (Option _root_.String) :=
  match self with | Gen.crs_text.Value.String text => some text | _ => none

@[nospecialize] def Gen.crs_text.trim_bom {α : Type} [Num α] (text : String) : String :=
  Rs.trimStartMatches (Rs.trim text) (Rs.pChar '﻿')

@[nospecialize] def Gen.crs_text.is_derived_projected {α : Type} [Num α] (text : String) : Bool :=
  (let text'1 := (Gen.crs_text.trim_bom (α := α)) text; let head := String.ofList (Rs.takeWhileA (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.chars text'1)).toList; (Rs.eqIgnoreCase head "DERIVEDPROJCRS") && (Rs.startsWith (Rs.trimStart (Rs.sliceStr text'1 (Rs.slen head) (Rs.slen text'1))) (Rs.pChar '[')))

@[nospecialize] def Gen.crs_text.wkt_keyword {α : Type} [Num α] (head : String) : Bool :=
  match Rs.upper head with | "GEOGCS" | "GEOGCRS" | "GEODCRS" | "GEOGRAPHICCRS" | "BASEGEOGCRS" | "BASEGEODCRS" | "PROJCS" | "PROJCRS" | "PROJECTEDCRS" | "BASEPROJCRS" | "BOUNDCRS" | "COMPOUNDCRS" | "VERTCRS" | "VERT_CS" | "VERTICALCRS" | "GEOCCS" | "GEOCENTRICCRS" | "ENGCRS" | "ENGINEERINGCRS" | "TIMECRS" | "DERIVEDPROJCRS" => true | _ => false

@[nospecialize] def Gen.crs_text.is_wkt_head {α : Type} [Num α] (text : String) : Bool := Id.run do
  let head := String.ofList (Rs.takeWhileA (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.chars text)).toList
  if head.isEmpty = true then
    return false
  let rest := Rs.trimStart (Rs.sliceStr text (Rs.slen head) (Rs.slen text))
  return (Rs.startsWith rest (Rs.pChar '[')) && ((Gen.crs_text.wkt_keyword (α := α)) head)

structure Gen.crs_text.Shape (α : Type) where
  a : α
  rf : (Option α)
  b : (Option α)
deriving Inhabited

@[nospecialize] def Gen.crs_text.format_number {α : Type} [Num α] (value : α) : String := Id.run do
  let mut text := Num.fixed 15 value
  match Rs.find text (Rs.pChar '.') with
  | some dot =>
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Rs.endsWith text (Rs.pChar '0')) = true) ∧ ((Rs.slen text) > (dot + (2 : Int)))) then break
      let t'1 := (Rs.chars text).back?
      text := String.ofList text.toList.dropLast
  | _ =>
    pure ()
  return text

@[nospecialize] def Gen.crs_text.Shape.clause {α : Type} [Num α] (self : (Gen.crs_text.Shape α)) : String :=
  match self.rf.filter (fun (rf : α) => decide (rf > (0.0 : α))) with | some rf => "+a=" ++ ((Gen.crs_text.format_number (α := α)) self.a) ++ " +rf=" ++ ((Gen.crs_text.format_number (α := α)) rf) | _ => (match self.b with | some b => "+a=" ++ ((Gen.crs_text.format_number (α := α)) self.a) ++ " +b=" ++ ((Gen.crs_text.format_number (α := α)) b) | _ => "+a=" ++ ((Gen.crs_text.format_number (α := α)) self.a) ++ " +b=" ++ ((Gen.crs_text.format_number (α := α)) self.a))

inductive Gen.crs_text.Quantity where
  | Angle
  | Length
  | Scale
deriving Inhabited, Repr, DecidableEq
def Gen.crs_text.Quantity.toIdx : Gen.crs_text.Quantity → Int
  | .Angle => 0
  | .Length => 1
  | .Scale => 2

@[nospecialize] def Gen.crs_text.DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

@[nospecialize] def Gen.crs_text.norm {α : Type} [Num α] (name : String) : String := Id.run do
  let mut out : String := ""
  let mut space := false
  for ch in Rs.chars name do
    let ch'1 := if (ch = '_') ∨ (ch = '-') then ' ' else (Rs.lowerC ch)
    if (Rs.isAsciiWs (Rs.cp ch'1)) = true then
      if (¬ (space = true)) ∧ (¬ (out.isEmpty = true)) then
        out := out.push ' '
      space := true
    else
      space := false
      out := out.push ch'1
  return out

@[nospecialize] def Gen.crs_text.named_factor {α : Type} [Num α] (name : String) : (Except String α) :=
  match (Gen.crs_text.norm (α := α)) name with | "degree" | "degrees" | "deg" => .ok (Gen.crs_text.DEG_TO_RAD (α := α) : α) | "radian" | "radians" | "rad" => .ok (1.0 : α) | "grad" | "grads" | "gon" => .ok ((Num.pi : α) / (200.0 : α)) | "metre" | "meter" | "m" | "unity" => .ok (1.0 : α) | _ => .error ("parameter unit `" ++ name ++ "` is not built")

@[nospecialize] def Gen.crs_text.scale_quantity {α : Type} [Num α] (value : α) (quantity : Gen.crs_text.Quantity) (factor : α) : (Except String α) := do
  if (¬ ((Num.isFinite factor) = true)) ∨ (Num.eq factor (0.0 : α)) then
    throw "parameter unit is not built"
  let scaled := match quantity with | Gen.crs_text.Quantity.Angle => (value * factor) / (Gen.crs_text.DEG_TO_RAD (α := α) : α) | Gen.crs_text.Quantity.Length | Gen.crs_text.Quantity.Scale => value * factor
  if (Num.isFinite scaled) = true then
    return scaled
  else
    throw "parameter value is not finite"

@[nospecialize] def Gen.crs_text.apply_json_unit {α : Type} [Num α] (value : α) (quantity : Gen.crs_text.Quantity) (unit : (Gen.crs_text.Value α)) : (Except String α) := do
  let mut t'1 : α := default
  match unit with
  | Gen.crs_text.Value.Number factor =>
    t'1 := factor
  | Gen.crs_text.Value.String name =>
    let t'4 ← (Gen.crs_text.named_factor (α := α)) name
    t'1 := t'4
  | Gen.crs_text.Value.Object object =>
    match (Gen.crs_text.Object.get (α := α) object "conversion_factor").bind (Gen.crs_text.Value.as_f64 (α := α)) with
    | some factor =>
      t'1 := factor
    | _ =>
      match (Gen.crs_text.Object.get (α := α) object "name").bind (Gen.crs_text.Value.as_str (α := α)) with
      | some name =>
        let t'6 ← (Gen.crs_text.named_factor (α := α)) name
        t'1 := t'6
      | _ =>
        throw "parameter unit is not built"
  | _ =>
    throw "parameter unit is not built"
  let factor := t'1
  (Gen.crs_text.scale_quantity (α := α)) value quantity factor

@[nospecialize] def Gen.crs_text.emit_method {α : Type} [Num α] (name : String) (shape : (Gen.crs_text.Shape α)) (params : (Array (String × α))) : (Except String (String × (Array (String × α)))) := do
  let mut params := params
  let method := (Gen.crs_text.norm (α := α)) name
  let mut t'1 : (String × Bool × Bool × Bool) := default
  match method with
  | "transverse mercator" =>
    t'1 := ("tmerc", false, false, false)
  | "lambert conic conformal (2sp)" | "lambert conic conformal 2sp" | "lambert conformal conic 2sp" | "lambert conformal conic (2sp)" =>
    t'1 := ("lcc", false, false, false)
  | "lambert conic conformal (1sp)" | "lambert conic conformal 1sp" | "lambert conformal conic 1sp" | "lambert conformal conic (1sp)" =>
    t'1 := ("lcc", false, true, false)
  | "mercator (variant a)" | "mercator variant a" | "mercator (1sp)" | "mercator 1sp" | "mercator" =>
    t'1 := ("merc", false, false, true)
  | "mercator (variant b)" | "mercator variant b" | "mercator (2sp)" | "mercator 2sp" =>
    t'1 := ("merc", false, false, false)
  | "popular visualisation pseudo mercator" | "mercator auxiliary sphere" =>
    t'1 := ("merc", true, false, false)
  | "albers equal area" | "albers conic equal area" =>
    t'1 := ("aea", false, false, false)
  | "lambert azimuthal equal area" =>
    t'1 := ("laea", false, false, false)
  | "cassini soldner" =>
    t'1 := ("cass", false, false, false)
  | "oblique stereographic" =>
    t'1 := ("sterea", false, false, false)
  | "polar stereographic (variant a)" | "polar stereographic variant a" | "polar stereographic (variant b)" | "polar stereographic variant b" | "stereographic" =>
    t'1 := ("stere", false, false, false)
  | "american polyconic" =>
    t'1 := ("poly", false, false, false)
  | "krovak" | "krovak north orientated" | "krovak (north orientated)" =>
    t'1 := ("krovak", false, false, false)
  | "new zealand map grid" =>
    t'1 := ("nzmg", false, false, false)
  | "equidistant cylindrical" | "equirectangular" =>
    t'1 := ("eqc", false, false, false)
  | "lambert cylindrical equal area" =>
    t'1 := ("cea", false, false, false)
  | "bonne" =>
    t'1 := ("bonne", false, false, false)
  | "orthographic" =>
    t'1 := ("ortho", false, false, false)
  | "azimuthal equidistant" =>
    t'1 := ("aeqd", false, false, false)
  | "hotine oblique mercator (variant a)" | "hotine oblique mercator variant a" | "hotine oblique mercator (variant b)" | "hotine oblique mercator variant b" =>
    t'1 := ("omerc", false, false, false)
  | _ =>
    throw ("conversion method `" ++ name ++ "` is not built")
  let (proj, sphere, one_sp, merc_origin) := t'1
  if (one_sp = true) ∧ (¬ ((params.any (fun ((key, _) : (String × α)) => decide (key = "lat_1"))) = true)) then
    match params.find? (fun ((key, _) : (String × α)) => decide (key = "lat_0")) with
    | some (_, lat) =>
      params := params.push ("lat_1", lat)
    | _ =>
      pure ()
  if merc_origin = true then
    match params.find? (fun ((key, _) : (String × α)) => decide (key = "lat_0")) with
    | some (_, lat) =>
      if (Num.abs lat) > (1.0e-12 : α) then
        throw ("Mercator latitude of origin " ++ (Num.disp lat) ++ " is not built")
    | _ =>
      pure ()
    params := params.filter (fun ((key, _) : (String × α)) => decide (key ≠ "lat_0"))
  let mut parts := #["+proj=" ++ proj]
  for t'24 in Rs.rangeI 0 (Int.ofNat params.size) do
    let t'27 := t'24
    let t'30 := t'24
    if (merc_origin = true) ∧ ((Rs.idx params t'27).1 = "lat_0") then
      continue
    parts := parts.push ("+" ++ (Rs.idx params t'27).1 ++ "=" ++ ((Gen.crs_text.format_number (α := α)) (Rs.idx params t'30).2))
  if sphere = true then
    parts := parts.push ("+a=" ++ ((Gen.crs_text.format_number (α := α)) shape.a) ++ " +b=" ++ ((Gen.crs_text.format_number (α := α)) shape.a))
  else
    parts := parts.push (Gen.crs_text.Shape.clause (α := α) shape)
  parts := parts.push "+no_defs"
  return (Rs.join parts " ", params)

@[nospecialize] def Gen.crs_text.Shape.new {α : Type} [Num α] (a : α) (rf : (Option α)) (b : (Option α)) : (Option (Gen.crs_text.Shape α)) := Id.run do
  if (¬ ((Num.isFinite a) = true)) ∨ (a ≤ (0.0 : α)) then
    return none
  if (rf.isNone = true) ∧ (b.isNone = true) then
    return none
  return some ({ a := a, rf := rf, b := b } : (Gen.crs_text.Shape α))

@[nospecialize] def Gen.crs_text.walk_ellipsoid.once {α : Type} [Num α] (rec' : ∀ (value : (Gen.crs_text.Value α)) (found : (Option (Gen.crs_text.Shape α))), (Option (Gen.crs_text.Shape α))) (value : (Gen.crs_text.Value α)) (found : (Option (Gen.crs_text.Shape α))) : (Option (Gen.crs_text.Shape α)) := Id.run do
  let mut found := found
  if found.isSome = true then
    return found
  match value with
  | Gen.crs_text.Value.Object object =>
    match (Gen.crs_text.Object.get (α := α) object "semi_major_axis").bind (Gen.crs_text.Value.as_f64 (α := α)) with
    | some axis =>
      let rf := (Gen.crs_text.Object.get (α := α) object "inverse_flattening").bind (Gen.crs_text.Value.as_f64 (α := α))
      let b := (Gen.crs_text.Object.get (α := α) object "semi_minor_axis").bind (Gen.crs_text.Value.as_f64 (α := α))
      match (Gen.crs_text.Shape.new (α := α)) axis rf b with
      | some shape =>
        found := some shape
        return found
      | _ =>
        pure ()
    | _ =>
      pure ()
    for (_, child) in object.f0 do
      let t'3 := rec' child found
      found := t'3
  | Gen.crs_text.Value.Array items =>
    for item in items do
      let t'6 := rec' item found
      found := t'6
  | _ =>
    pure ()
  return found

@[nospecialize] def Gen.crs_text.walk_ellipsoid.deep {α : Type} [Num α] (n : Nat) : ∀ (value : (Gen.crs_text.Value α)) (found : (Option (Gen.crs_text.Shape α))), (Option (Gen.crs_text.Shape α)) :=
  match n with
  | 0 => fun value found => default
  | n + 1 => fun value found => Gen.crs_text.walk_ellipsoid.once (α := α) (Gen.crs_text.walk_ellipsoid.deep (α := α) n) value found

@[nospecialize] def Gen.crs_text.walk_ellipsoid {α : Type} [Num α] (value : (Gen.crs_text.Value α)) (found : (Option (Gen.crs_text.Shape α))) : (Option (Gen.crs_text.Shape α)) :=
  Gen.crs_text.walk_ellipsoid.once (α := α) (Gen.crs_text.walk_ellipsoid.deep (α := α) Rs.loopFuel) value found

@[nospecialize] def Gen.crs_text.json_ellipsoid {α : Type} [Num α] (root : (Gen.crs_text.Object α)) : (Except String (Gen.crs_text.Shape α)) := do
  let mut found : (Option (Gen.crs_text.Shape α)) := none
  let t'2 := Gen.crs_text.walk_ellipsoid (α := α) (Gen.crs_text.Value.Object root) found
  found := t'2
  Rs.okOr found "CRS has no ellipsoid"

@[nospecialize] def Gen.crs_text.json_method {α : Type} [Num α] (conversion : (Gen.crs_text.Object α)) : (Except String String) :=
  match Gen.crs_text.Object.get (α := α) conversion "method" with | some (Gen.crs_text.Value.String text) => .ok text | some (Gen.crs_text.Value.Object object) => Rs.okOr ((Gen.crs_text.Object.get (α := α) object "name").bind (Gen.crs_text.Value.as_str (α := α))) "conversion method has no name" | _ => .error "conversion method has no name"

@[nospecialize] def Gen.crs_text.param_key {α : Type} [Num α] (name : String) : (Except String (String × Gen.crs_text.Quantity)) := do
  let mut t'1 : (String × Gen.crs_text.Quantity) := default
  match (Gen.crs_text.norm (α := α)) name with
  | "latitude of natural origin" | "latitude of origin" | "latitude of false origin" =>
    t'1 := ("lat_0", Gen.crs_text.Quantity.Angle)
  | "longitude of natural origin" | "longitude of origin" | "longitude of false origin" | "central meridian" =>
    t'1 := ("lon_0", Gen.crs_text.Quantity.Angle)
  | "scale factor at natural origin" | "scale factor" | "scale factor at false origin" | "scale factor on initial line" =>
    t'1 := ("k_0", Gen.crs_text.Quantity.Scale)
  | "false easting" | "easting at false origin" =>
    t'1 := ("x_0", Gen.crs_text.Quantity.Length)
  | "false northing" | "northing at false origin" =>
    t'1 := ("y_0", Gen.crs_text.Quantity.Length)
  | "latitude of 1st standard parallel" | "standard parallel 1" =>
    t'1 := ("lat_1", Gen.crs_text.Quantity.Angle)
  | "latitude of 2nd standard parallel" | "standard parallel 2" =>
    t'1 := ("lat_2", Gen.crs_text.Quantity.Angle)
  | "latitude of pseudo standard parallel" | "latitude of standard parallel" =>
    t'1 := ("lat_ts", Gen.crs_text.Quantity.Angle)
  | "azimuth of initial line" | "azimuth" =>
    t'1 := ("alpha", Gen.crs_text.Quantity.Angle)
  | "angle from rectified to skewed grid" =>
    t'1 := ("gamma", Gen.crs_text.Quantity.Angle)
  | "rectified grid angle" =>
    t'1 := ("gamma", Gen.crs_text.Quantity.Angle)
  | _ =>
    throw ("parameter `" ++ name ++ "` is not built")
  let key := t'1
  return key

@[nospecialize] def Gen.crs_text.json_proj {α : Type} [Num α] (text : String) : (Except String String) := do
  let t'1 ← (Gen.crs_text.parse_json (α := α)) text
  let value := t'1
  let t'2 ← Rs.okOr (Gen.crs_text.Value.as_object (α := α) value) "PROJJSON root is not an object"
  let root := t'2
  let t'3 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) root "type").bind (Gen.crs_text.Value.as_str (α := α))) "PROJJSON has no type"
  let kind := t'3
  match kind with
  | "GeographicCRS" =>
    let t'5 ← (Gen.crs_text.json_ellipsoid (α := α)) root
    let shape := t'5
    return "+proj=longlat " ++ (Gen.crs_text.Shape.clause (α := α) shape) ++ " +no_defs"
  | "ProjectedCRS" =>
    let t'7 ← (Gen.crs_text.json_ellipsoid (α := α)) root
    let shape := t'7
    let t'8 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) root "conversion").bind (Gen.crs_text.Value.as_object (α := α))) "ProjectedCRS has no conversion"
    let conversion := t'8
    let t'9 ← (Gen.crs_text.json_method (α := α)) conversion
    let name := t'9
    let mut params : (Array (String × α)) := #[]
    match (Gen.crs_text.Object.get (α := α) conversion "parameters").bind (Gen.crs_text.Value.as_array (α := α)) with
    | some items =>
      for item in items do
        let t'10 ← Rs.okOr (Gen.crs_text.Value.as_object (α := α) item) "PROJJSON parameter is not an object"
        let object := t'10
        let t'11 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) object "name").bind (Gen.crs_text.Value.as_str (α := α))) "PROJJSON parameter has no name"
        let pname := t'11
        let t'12 ← (Gen.crs_text.param_key (α := α)) pname
        let (key, quantity) := t'12
        let t'13 ← Rs.okOr ((Gen.crs_text.Object.get (α := α) object "value").bind (Gen.crs_text.Value.as_f64 (α := α))) ("parameter `" ++ pname ++ "` has no value")
        let number := t'13
        let mut t'14 : α := default
        match Gen.crs_text.Object.get (α := α) object "unit" with
        | some unit =>
          let t'15 ← (Gen.crs_text.apply_json_unit (α := α)) number quantity unit
          t'14 := t'15
        | none =>
          t'14 := number
        let value'16 := t'14
        if (params.any (fun ((existing, _) : (String × α)) => decide (existing = key))) = true then
          throw ("parameter `" ++ key ++ "` is repeated")
        params := params.push (key, value'16)
    | _ =>
      pure ()
    let t'19 := Gen.crs_text.emit_method (α := α) name shape params
    match t'19 with
    | .ok (t'17, t'18) =>
      params := t'18
    | .error _ => pure ()
    Except.map (fun x => x.1) t'19
  | other =>
    throw (other ++ " is not a geographic or projected CRS")

mutual

inductive Gen.crs_text.Item (α : Type) where
  | String (f0 : _root_.String)
  | Number (f0 : α)
  | Node (f0 : (Gen.crs_text.Node α))

structure Gen.crs_text.Node (α : Type) where
  keyword : String
  values : (Array (Gen.crs_text.Item α))

end

instance Gen.crs_text.Item.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.crs_text.Item α) := ⟨.String default⟩
instance Gen.crs_text.Node.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.crs_text.Node α) := ⟨⟨default, default⟩⟩

@[nospecialize] def Gen.crs_text.collect.once {α : Type} [Num α] (rec' : ∀ (node : (Gen.crs_text.Node α)) (keyword : String) (out : (Array (Gen.crs_text.Node α))), (Array (Gen.crs_text.Node α))) (node : (Gen.crs_text.Node α)) (keyword : String) (out : (Array (Gen.crs_text.Node α))) : (Array (Gen.crs_text.Node α)) := Id.run do
  let mut out := out
  if (Rs.eqIgnoreCase node.keyword keyword) = true then
    out := out.push node
  for item in node.values do
    match item with
    | Gen.crs_text.Item.Node child =>
      let t'3 := rec' child keyword out
      out := t'3
    | _ =>
      pure ()
  return out

@[nospecialize] def Gen.crs_text.collect.deep {α : Type} [Num α] (n : Nat) : ∀ (node : (Gen.crs_text.Node α)) (keyword : String) (out : (Array (Gen.crs_text.Node α))), (Array (Gen.crs_text.Node α)) :=
  match n with
  | 0 => fun node keyword out => default
  | n + 1 => fun node keyword out => Gen.crs_text.collect.once (α := α) (Gen.crs_text.collect.deep (α := α) n) node keyword out

@[nospecialize] def Gen.crs_text.collect {α : Type} [Num α] (node : (Gen.crs_text.Node α)) (keyword : String) (out : (Array (Gen.crs_text.Node α))) : (Array (Gen.crs_text.Node α)) :=
  Gen.crs_text.collect.once (α := α) (Gen.crs_text.collect.deep (α := α) Rs.loopFuel) node keyword out

@[nospecialize] def Gen.crs_text.find_all {α : Type} [Num α] (node : (Gen.crs_text.Node α)) (keyword : String) : (Array (Gen.crs_text.Node α)) := Id.run do
  let mut out : (Array (Gen.crs_text.Node α)) := #[]
  let t'2 := Gen.crs_text.collect (α := α) node keyword out
  out := t'2
  return out

@[nospecialize] def Gen.crs_text.find_one {α : Type} [Num α] (node : (Gen.crs_text.Node α)) (keywords : (Array String)) : (Option (Gen.crs_text.Node α)) := Id.run do
  for keyword in keywords do
    let found := (Gen.crs_text.find_all (α := α)) node keyword
    match Rs.getO found 0 with
    | some first =>
      return some first
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.crs_text.numbers_of {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Array α) :=
  node.values.filterMap (fun (item : (Gen.crs_text.Item α)) => match item with | Gen.crs_text.Item.Number value => some value | _ => none)

@[nospecialize] def Gen.crs_text.ellipsoid_of {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Except String (Gen.crs_text.Shape α)) := do
  let t'1 ← Rs.okOr ((Gen.crs_text.find_one (α := α)) node #["SPHEROID", "ELLIPSOID"]) "CRS has no ellipsoid"
  let spheroid := t'1
  let numbers := (Gen.crs_text.numbers_of (α := α)) spheroid
  let t'2 ← Rs.okOr (Rs.getO numbers 0) "ellipsoid has no semi-major axis"
  let a := t'2
  let rf := Rs.getO numbers (1 : Int)
  Rs.okOr ((Gen.crs_text.Shape.new (α := α)) a rf none) "ellipsoid axes are not usable"

@[nospecialize] def Gen.crs_text.greenwich {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Except String Unit) := do
  let some prime := (Gen.crs_text.find_one (α := α)) node #["PRIMEM", "PRIMEMERIDIAN"]
    | return ()
  let some longitude := Rs.getO ((Gen.crs_text.numbers_of (α := α)) prime) 0
    | return ()
  if (Num.abs longitude) > (1.0e-8 : α) then
    throw ("prime meridian " ++ (Num.disp longitude) ++ " is not built")
  return ()

@[nospecialize] def Gen.crs_text.has_keyword.once {α : Type} [Num α] (rec' : ∀ (node : (Gen.crs_text.Node α)) (keyword : String), Bool) (node : (Gen.crs_text.Node α)) (keyword : String) : Bool := Id.run do
  if (Rs.eqIgnoreCase node.keyword keyword) = true then
    return true
  return node.values.any (fun (item : (Gen.crs_text.Item α)) => match item with | Gen.crs_text.Item.Node child => (rec') child keyword | _ => false)

@[nospecialize] def Gen.crs_text.has_keyword.deep {α : Type} [Num α] (n : Nat) : ∀ (node : (Gen.crs_text.Node α)) (keyword : String), Bool :=
  match n with
  | 0 => fun node keyword => default
  | n + 1 => fun node keyword => Gen.crs_text.has_keyword.once (α := α) (Gen.crs_text.has_keyword.deep (α := α) n) node keyword

@[nospecialize] def Gen.crs_text.has_keyword {α : Type} [Num α] (node : (Gen.crs_text.Node α)) (keyword : String) : Bool :=
  Gen.crs_text.has_keyword.once (α := α) (Gen.crs_text.has_keyword.deep (α := α) Rs.loopFuel) node keyword

structure Gen.crs_text.WktParser where
  text : String
  index : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.crs_text.WktParser.bump {α : Type} [Num α] (self : Gen.crs_text.WktParser) : ((Option Char) × Gen.crs_text.WktParser) := Id.run do
  let mut self := self
  let some t'1 := Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0
    | return (none, self)
  let ch := t'1
  self := ({ self with index := self.index + (Int.ofNat ch.utf8Size) } : Gen.crs_text.WktParser)
  return (some ch, self)

@[nospecialize] def Gen.crs_text.MAX_WKT_LEVELS {α : Type} [Num α] : Int :=
  (16 : Int)

@[nospecialize] def Gen.crs_text.WktParser.skip {α : Type} [Num α] (self : Gen.crs_text.WktParser) : Gen.crs_text.WktParser := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (ch : Char) => Rs.isAsciiWs (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
  return self

@[nospecialize] def Gen.crs_text.WktParser.number {α : Type} [Num α] (self : Gen.crs_text.WktParser) : (Except String (α × Gen.crs_text.WktParser)) := do
  let mut self := self
  let t'2 := Gen.crs_text.WktParser.skip (α := α) self
  self := t'2
  let start := self.index
  if (match Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0 with | some '+' | some '-' => true | _ => false) = true then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
  let digits := self.index
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (ch : Char) => Rs.isDigit (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
  if self.index = digits then
    throw "WKT number is empty"
  if (Rs.startsWith (Rs.sliceStr self.text self.index (Rs.slen self.text)) (Rs.pChar '.')) = true then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
    let fraction := self.index
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (ch : Char) => Rs.isDigit (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true) then break
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
    if self.index = fraction then
      throw "WKT number is empty"
  if ((Option.map (fun (ch : Char) => (decide (ch = 'e')) || (decide (ch = 'E'))) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true then
    let mark := self.index
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
    if (match Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0 with | some '+' | some '-' => true | _ => false) = true then
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
    let exp := self.index
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (ch : Char) => Rs.isDigit (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true) then break
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
    if self.index = exp then
      self := ({ self with index := mark } : Gen.crs_text.WktParser)
  let t'3 ← Rs.okOr ((Rs.parseF (Rs.sliceStr self.text start self.index) : Except Unit α).toOption.filter (fun (number : α) => Num.isFinite number)) "WKT number is not finite"
  return (t'3, self)

@[nospecialize] def Gen.crs_text.WktParser.peek {α : Type} [Num α] (self : Gen.crs_text.WktParser) : ((Option Char) × Gen.crs_text.WktParser) := Id.run do
  let mut self := self
  let t'2 := Gen.crs_text.WktParser.skip (α := α) self
  self := t'2
  return (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0, self)

@[nospecialize] def Gen.crs_text.WktParser.string {α : Type} [Num α] (self : Gen.crs_text.WktParser) : (Except String (String × Gen.crs_text.WktParser)) := do
  let mut self := self
  let (t'1, t'2) := Gen.crs_text.WktParser.bump (α := α) self
  self := t'2
  if t'1 ≠ (some '"') then
    throw "WKT string is not quoted"
  let mut out : String := ""
  for _ in [0:Rs.loopFuel] do
    let (t'3, t'4) := Gen.crs_text.WktParser.bump (α := α) self
    self := t'4
    match t'3 with
    | some '"' =>
      if (Rs.startsWith (Rs.sliceStr self.text self.index (Rs.slen self.text)) (Rs.pChar '"')) = true then
        self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
        out := out.push '"'
      else
        return (out, self)
    | some ch =>
      out := out.push ch
    | none =>
      throw "WKT string is not closed"
  throw default

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.crs_text.WktParser.item.Cycle (α : Type) [Num α] where
  crs_text_WktParser_item : ∀ (self : Gen.crs_text.WktParser) (level : Int), (Except String ((Gen.crs_text.Item α) × Gen.crs_text.WktParser))
  crs_text_WktParser_node : ∀ (self : Gen.crs_text.WktParser) (level : Int), (Except String ((Gen.crs_text.Node α) × Gen.crs_text.WktParser))

@[nospecialize] def Gen.crs_text.WktParser.item.once {α : Type} [Num α] (rec' : Unit → Gen.crs_text.WktParser.item.Cycle α) (self : Gen.crs_text.WktParser) (level : Int) : (Except String ((Gen.crs_text.Item α) × Gen.crs_text.WktParser)) := do
  let mut self := self
  if level = (Gen.crs_text.MAX_WKT_LEVELS (α := α) : Int) then
    throw "WKT has too many nesting levels"
  let (t'1, t'2) := Gen.crs_text.WktParser.peek (α := α) self
  self := t'2
  let t'3 := t'1
  match t'3 with
  | some '"' =>
    let (t'5, t'6) ← Gen.crs_text.WktParser.string (α := α) self
    self := t'6
    return (Gen.crs_text.Item.String t'5, self)
  | some ch =>
    if ((Rs.isAlpha (Rs.cp ch)) = true) then
      let (t'8, t'9) ← (rec' ()).crs_text_WktParser_node self level
      self := t'9
      return (Gen.crs_text.Item.Node t'8, self)
    else
      match t'3 with
      | some ch =>
        if (((((Rs.isDigit (Rs.cp ch)) = true) ∨ (ch = '-')) ∨ (ch = '+')) ∨ (ch = '.')) then
          let (t'11, t'12) ← Gen.crs_text.WktParser.number (α := α) self
          self := t'12
          return (Gen.crs_text.Item.Number t'11, self)
        else
          match t'3 with
          | _ =>
            throw "WKT value is not a string, number, or node"
      | _ =>
        match t'3 with
        | _ =>
          throw "WKT value is not a string, number, or node"
  | _ =>
    match t'3 with
    | some ch =>
      if (((((Rs.isDigit (Rs.cp ch)) = true) ∨ (ch = '-')) ∨ (ch = '+')) ∨ (ch = '.')) then
        let (t'16, t'17) ← Gen.crs_text.WktParser.number (α := α) self
        self := t'17
        return (Gen.crs_text.Item.Number t'16, self)
      else
        match t'3 with
        | _ =>
          throw "WKT value is not a string, number, or node"
    | _ =>
      match t'3 with
      | _ =>
        throw "WKT value is not a string, number, or node"

@[nospecialize] def Gen.crs_text.WktParser.node.once {α : Type} [Num α] (rec' : Unit → Gen.crs_text.WktParser.item.Cycle α) (self : Gen.crs_text.WktParser) (level : Int) : (Except String ((Gen.crs_text.Node α) × Gen.crs_text.WktParser)) := do
  let mut self := self
  let t'2 := Gen.crs_text.WktParser.skip (α := α) self
  self := t'2
  let start := self.index
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
  if self.index = start then
    throw "WKT is missing a keyword"
  let keyword := Rs.sliceStr self.text start self.index
  let t'4 := Gen.crs_text.WktParser.skip (α := α) self
  self := t'4
  let (t'5, t'6) := Gen.crs_text.WktParser.peek (α := α) self
  self := t'6
  if (match t'5 with | some ',' | some ']' => true | _ => false) = true then
    return (({ keyword := keyword, values := #[] } : (Gen.crs_text.Node α)), self)
  let (t'7, t'8) := Gen.crs_text.WktParser.bump (α := α) self
  self := t'8
  if t'7 ≠ (some '[') then
    throw ("WKT keyword " ++ keyword ++ " has no body")
  let mut values : (Array (Gen.crs_text.Item α)) := #[]
  let t'10 := Gen.crs_text.WktParser.skip (α := α) self
  self := t'10
  let (t'11, t'12) := Gen.crs_text.WktParser.peek (α := α) self
  self := t'12
  if t'11 = (some ']') then
    let (t'13, t'14) := Gen.crs_text.WktParser.bump (α := α) self
    self := t'14
    return (({ keyword := keyword, values := values } : (Gen.crs_text.Node α)), self)
  for _ in [0:Rs.loopFuel] do
    let (t'15, t'16) ← (rec' ()).crs_text_WktParser_item self (level + (1 : Int))
    self := t'16
    values := values.push t'15
    let t'18 := Gen.crs_text.WktParser.skip (α := α) self
    self := t'18
    let (t'19, t'20) := Gen.crs_text.WktParser.peek (α := α) self
    self := t'20
    match t'19 with
    | some ',' =>
      let (t'22, t'23) := Gen.crs_text.WktParser.bump (α := α) self
      self := t'23
    | some ']' =>
      let (t'25, t'26) := Gen.crs_text.WktParser.bump (α := α) self
      self := t'26
      break
    | _ =>
      throw ("WKT keyword " ++ keyword ++ " is not closed")
  return (({ keyword := keyword, values := values } : (Gen.crs_text.Node α)), self)

@[nospecialize] def Gen.crs_text.WktParser.item.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.crs_text.WktParser.item.Cycle α :=
  match n with
  | 0 => fun _ => {
      crs_text_WktParser_item := fun self level => default
      crs_text_WktParser_node := fun self level => default
    }
  | n + 1 => fun _ => {
      crs_text_WktParser_item := fun self level => Gen.crs_text.WktParser.item.once (α := α) (Gen.crs_text.WktParser.item.deep (α := α) n) self level
      crs_text_WktParser_node := fun self level => Gen.crs_text.WktParser.node.once (α := α) (Gen.crs_text.WktParser.item.deep (α := α) n) self level
    }

@[nospecialize] def Gen.crs_text.WktParser.item {α : Type} [Num α] (self : Gen.crs_text.WktParser) (level : Int) : (Except String ((Gen.crs_text.Item α) × Gen.crs_text.WktParser)) :=
  Gen.crs_text.WktParser.item.once (α := α) (Gen.crs_text.WktParser.item.deep (α := α) Rs.loopFuel) self level

@[nospecialize] def Gen.crs_text.WktParser.node {α : Type} [Num α] (self : Gen.crs_text.WktParser) (level : Int) : (Except String ((Gen.crs_text.Node α) × Gen.crs_text.WktParser)) :=
  Gen.crs_text.WktParser.node.once (α := α) (Gen.crs_text.WktParser.item.deep (α := α) Rs.loopFuel) self level

@[nospecialize] def Gen.crs_text.parse_wkt {α : Type} [Num α] (text : String) : (Except String (Gen.crs_text.Node α)) := do
  let mut parser := ({ text := text, index := (0 : Int) } : Gen.crs_text.WktParser)
  let (t'1, t'2) ← Gen.crs_text.WktParser.node (α := α) parser (0 : Int)
  parser := t'2
  let node := t'1
  let t'4 := Gen.crs_text.WktParser.skip (α := α) parser
  parser := t'4
  if parser.index ≠ (Rs.slen parser.text) then
    throw "WKT has trailing text"
  return node

@[nospecialize] def Gen.crs_text.apply_unit {α : Type} [Num α] (value : α) (quantity : Gen.crs_text.Quantity) (unit : (Option (Gen.crs_text.Node α))) : (Except String α) := do
  let some unit'1 := unit
    | return value
  let t'3 ← Rs.okOr (Rs.getO ((Gen.crs_text.numbers_of (α := α)) unit'1) 0) "parameter unit has no factor"
  let factor := t'3
  (Gen.crs_text.scale_quantity (α := α)) value quantity factor

@[nospecialize] def Gen.crs_text.first_string {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Option String) :=
  node.values.findSome? (fun (item : (Gen.crs_text.Item α)) => match item with | Gen.crs_text.Item.String text => some text | _ => none)

@[nospecialize] def Gen.crs_text.parameter_number {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Except String (α × (Option (Gen.crs_text.Node α)))) := do
  let mut number : (Option α) := none
  let mut unit : (Option (Gen.crs_text.Node α)) := none
  let mut seen_name := false
  for item in node.values do
    let t'1 := item
    match t'1 with
    | Gen.crs_text.Item.String _ =>
      if (¬ (seen_name = true)) then
        seen_name := true
      else
        match t'1 with
        | Gen.crs_text.Item.Number value =>
          if (number.isNone = true) then
            number := some value
          else
            match t'1 with
            | Gen.crs_text.Item.Node child =>
              if ((number.isSome = true) ∧ (unit.isNone = true)) then
                unit := some child
              else
                match t'1 with
                | _ =>
                  pure ()
            | _ =>
              match t'1 with
              | _ =>
                pure ()
        | _ =>
          match t'1 with
          | Gen.crs_text.Item.Node child =>
            if ((number.isSome = true) ∧ (unit.isNone = true)) then
              unit := some child
            else
              match t'1 with
              | _ =>
                pure ()
          | _ =>
            match t'1 with
            | _ =>
              pure ()
    | _ =>
      match t'1 with
      | Gen.crs_text.Item.Number value =>
        if (number.isNone = true) then
          number := some value
        else
          match t'1 with
          | Gen.crs_text.Item.Node child =>
            if ((number.isSome = true) ∧ (unit.isNone = true)) then
              unit := some child
            else
              match t'1 with
              | _ =>
                pure ()
          | _ =>
            match t'1 with
            | _ =>
              pure ()
      | _ =>
        match t'1 with
        | Gen.crs_text.Item.Node child =>
          if ((number.isSome = true) ∧ (unit.isNone = true)) then
            unit := some child
          else
            match t'1 with
            | _ =>
              pure ()
        | _ =>
          match t'1 with
          | _ =>
            pure ()
  Rs.okOr (Option.map (fun (value : α) => (value, unit)) number) "parameter has no value"

@[nospecialize] def Gen.crs_text.projected_wkt {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Except String String) := do
  let t'1 ← (Gen.crs_text.ellipsoid_of (α := α)) node
  let shape := t'1
  let t'2 ← (Gen.crs_text.greenwich (α := α)) node
  let t'3 ← Rs.okOr ((Gen.crs_text.find_one (α := α)) node #["PROJECTION", "METHOD"]) (node.keyword ++ " has no conversion method")
  let method := t'3
  let t'4 ← Rs.okOr ((Gen.crs_text.first_string (α := α)) method) "conversion method has no name"
  let name := t'4
  let mut params : (Array (String × α)) := #[]
  for parameter in (Gen.crs_text.find_all (α := α)) node "PARAMETER" do
    let t'5 ← (Gen.crs_text.param_key (α := α)) (((Gen.crs_text.first_string (α := α)) parameter).getD "")
    let (key, quantity) := t'5
    let t'6 ← (Gen.crs_text.parameter_number (α := α)) parameter
    let (number, unit) := t'6
    let t'7 ← (Gen.crs_text.apply_unit (α := α)) number quantity unit
    let value := t'7
    if (params.any (fun ((existing, _) : (String × α)) => decide (existing = key))) = true then
      throw ("parameter `" ++ key ++ "` is repeated")
    params := params.push (key, value)
  let t'10 := Gen.crs_text.emit_method (α := α) name shape params
  match t'10 with
  | .ok (t'8, t'9) =>
    params := t'9
  | .error _ => pure ()
  Except.map (fun x => x.1) t'10

@[nospecialize] def Gen.crs_text.wkt_proj {α : Type} [Num α] (text : String) : (Except String String) := do
  let t'1 ← (Gen.crs_text.parse_wkt (α := α)) text
  let node := t'1
  if ((Gen.crs_text.has_keyword (α := α)) node "TOWGS84") = true then
    throw "WKT datum shift is not built"
  match Rs.upper node.keyword with
  | "GEOGCS" | "GEOGCRS" | "GEODCRS" | "GEOGRAPHICCRS" | "BASEGEOGCRS" | "BASEGEODCRS" =>
    let t'3 ← (Gen.crs_text.ellipsoid_of (α := α)) node
    let shape := t'3
    let t'4 ← (Gen.crs_text.greenwich (α := α)) node
    return "+proj=longlat " ++ (Gen.crs_text.Shape.clause (α := α) shape) ++ " +no_defs"
  | "PROJCS" | "PROJCRS" | "PROJECTEDCRS" | "BASEPROJCRS" =>
    (Gen.crs_text.projected_wkt (α := α)) node
  | _ =>
    throw (node.keyword ++ " is not a geographic or projected CRS")

@[nospecialize] def Gen.crs_text.to_proj {α : Type} [Num α] (text : String) : (Except String String) := do
  let text'1 := (Gen.crs_text.trim_bom (α := α)) text
  if (Rs.startsWith text'1 (Rs.pChar '{')) = true then
    return (← (Gen.crs_text.json_proj (α := α)) text'1)
  if ((Gen.crs_text.is_wkt_head (α := α)) text'1) = true then
    return (← (Gen.crs_text.wkt_proj (α := α)) text'1)
  throw "not WKT or PROJJSON"

@[nospecialize] def Gen.crs_text.is_crs_text {α : Type} [Num α] (text : String) : Bool :=
  (let text'1 := (Gen.crs_text.trim_bom (α := α)) text; ((Gen.crs_text.is_wkt_head (α := α)) text'1) || (Rs.startsWith text'1 (Rs.pChar '{')))

end ProjModel
