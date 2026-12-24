-- Written by formal/extract from src/crs_text.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.crs_text.DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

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

structure Gen.crs_text.JsonParser where
  bytes : (Array Int)
  index : Int
deriving Inhabited, Repr, DecidableEq

def Gen.crs_text.JsonParser.skip {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : Gen.crs_text.JsonParser := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isAsciiWs x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
  return self

def Gen.crs_text.JsonParser.peek {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : ((Option Int) × Gen.crs_text.JsonParser) := Id.run do
  let mut self := self
  let t'2 := Gen.crs_text.JsonParser.skip (α := α) self
  self := t'2
  return (Rs.getO self.bytes self.index, self)

def Gen.crs_text.JsonParser.eat {α : Type} [Num α] (self : Gen.crs_text.JsonParser) (expected : Int) : (Except String Gen.crs_text.JsonParser) := do
  let mut self := self
  let (t'1, t'2) := Gen.crs_text.JsonParser.peek (α := α) self
  self := t'2
  if t'1 = (some expected) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    return self
  else
    throw "PROJJSON syntax is not valid"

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

def Gen.crs_text.JsonParser.literal {α : Type} [Num α] (self : Gen.crs_text.JsonParser) (text : (Array Int)) (value : (Gen.crs_text.Value α)) : (Except String ((Gen.crs_text.Value α) × Gen.crs_text.JsonParser)) := do
  let mut self := self
  let t'2 := Gen.crs_text.JsonParser.skip (α := α) self
  self := t'2
  if ((Option.map (fun (rest : (Array Int)) => text.toList.isPrefixOf rest.toList) (if self.index ≤ (Int.ofNat self.bytes.size) ∧ (Int.ofNat self.bytes.size) ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes self.index (Int.ofNat self.bytes.size)) else none)).getD false) = true then
    self := ({ self with index := self.index + (Int.ofNat text.size) } : Gen.crs_text.JsonParser)
    return (value, self)
  else
    throw "PROJJSON literal is not valid"

def Gen.crs_text.Object.get {α : Type} [Num α] (self : (Gen.crs_text.Object α)) (key : String) : (Option (Gen.crs_text.Value α)) :=
  Option.map (fun ((_, value) : (String × (Gen.crs_text.Value α))) => value) (self.f0.find? (fun ((name, _) : (String × (Gen.crs_text.Value α))) => decide (name = key)))

inductive Gen.crs_text.Quantity where
  | Angle
  | Length
  | Scale
deriving Inhabited, Repr, DecidableEq
def Gen.crs_text.Quantity.toIdx : Gen.crs_text.Quantity → Int
  | .Angle => 0
  | .Length => 1
  | .Scale => 2

structure Gen.crs_text.Shape (α : Type) where
  a : α
  rf : (Option α)
  b : (Option α)
deriving Inhabited

def Gen.crs_text.Shape.new {α : Type} [Num α] (a : α) (rf : (Option α)) (b : (Option α)) : (Option (Gen.crs_text.Shape α)) := Id.run do
  if (¬ ((Num.isFinite a) = true)) ∨ (a ≤ (0.0 : α)) then
    return none
  if (rf.isNone = true) ∧ (b.isNone = true) then
    return none
  return some ({ a := a, rf := rf, b := b } : (Gen.crs_text.Shape α))

def Gen.crs_text.Value.as_array {α : Type} [Num α] (self : (Gen.crs_text.Value α)) : (Option (_root_.Array (Gen.crs_text.Value α))) :=
  match self with | Gen.crs_text.Value.Array items => some items | _ => none

def Gen.crs_text.Value.as_f64 {α : Type} [Num α] (self : (Gen.crs_text.Value α)) : (Option α) :=
  match self with | Gen.crs_text.Value.Number value => some value | Gen.crs_text.Value.String text => (Rs.parseF text : Except Unit α).toOption | _ => none

def Gen.crs_text.Value.as_object {α : Type} [Num α] (self : (Gen.crs_text.Value α)) : (Option (Gen.crs_text.Object α)) :=
  match self with | Gen.crs_text.Value.Object object => some object | _ => none

def Gen.crs_text.Value.as_str {α : Type} [Num α] (self : (Gen.crs_text.Value α)) : (Option _root_.String) :=
  match self with | Gen.crs_text.Value.String text => some text | _ => none

structure Gen.crs_text.WktParser where
  text : String
  index : Int
deriving Inhabited, Repr, DecidableEq

def Gen.crs_text.WktParser.bump {α : Type} [Num α] (self : Gen.crs_text.WktParser) : ((Option Char) × Gen.crs_text.WktParser) := Id.run do
  let mut self := self
  let some t'1 := Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0
    | return (none, self)
  let ch := t'1
  self := ({ self with index := self.index + (Int.ofNat ch.utf8Size) } : Gen.crs_text.WktParser)
  return (some ch, self)

def Gen.crs_text.WktParser.skip {α : Type} [Num α] (self : Gen.crs_text.WktParser) : Gen.crs_text.WktParser := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (ch : Char) => Rs.isAsciiWs (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
  return self

def Gen.crs_text.WktParser.peek {α : Type} [Num α] (self : Gen.crs_text.WktParser) : ((Option Char) × Gen.crs_text.WktParser) := Id.run do
  let mut self := self
  let t'2 := Gen.crs_text.WktParser.skip (α := α) self
  self := t'2
  return (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0, self)

def Gen.crs_text.WktParser.number {α : Type} [Num α] (self : Gen.crs_text.WktParser) : (Except String (α × Gen.crs_text.WktParser)) := do
  let mut self := self
  let t'2 := Gen.crs_text.WktParser.skip (α := α) self
  self := t'2
  let start := self.index
  if (match Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0 with | .some '+' | .some '-' => true | _ => false) = true then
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
    if (match Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0 with | .some '+' | .some '-' => true | _ => false) = true then
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
    let exp := self.index
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (ch : Char) => Rs.isDigit (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true) then break
      self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
    if self.index = exp then
      self := ({ self with index := mark } : Gen.crs_text.WktParser)
  let t'3 ← Except.mapError (fun (_ : Unit) => "WKT number is not finite") (Rs.parseF (Rs.sliceStr self.text start self.index) : Except Unit α)
  return (t'3, self)

def Gen.crs_text.WktParser.string {α : Type} [Num α] (self : Gen.crs_text.WktParser) : (Except String (String × Gen.crs_text.WktParser)) := do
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
    | .some '"' =>
      if (Rs.startsWith (Rs.sliceStr self.text self.index (Rs.slen self.text)) (Rs.pChar '"')) = true then
        self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
        out := out.push '"'
      else
        return (out, self)
    | .some ch =>
      out := out.push ch
    | .none =>
      throw "WKT string is not closed"
  throw default

mutual

partial def Gen.crs_text.WktParser.item {α : Type} [Num α] (self : Gen.crs_text.WktParser) : (Except String ((Gen.crs_text.Item α) × Gen.crs_text.WktParser)) := do
  let mut self := self
  let (t'1, t'2) := Gen.crs_text.WktParser.peek (α := α) self
  self := t'2
  let t'3 := t'1
  match t'3 with
  | .some '"' =>
    let (t'4, t'5) ← Gen.crs_text.WktParser.string (α := α) self
    self := t'5
    return (Gen.crs_text.Item.String t'4, self)
  | .some ch =>
    if ((Rs.isAlpha (Rs.cp ch)) = true) then
      let (t'6, t'7) ← Gen.crs_text.WktParser.node (α := α) self
      self := t'7
      return (Gen.crs_text.Item.Node t'6, self)
    else
      match t'3 with
      | .some ch =>
        if (((((Rs.isDigit (Rs.cp ch)) = true) ∨ (ch = '-')) ∨ (ch = '+')) ∨ (ch = '.')) then
          let (t'8, t'9) ← Gen.crs_text.WktParser.number (α := α) self
          self := t'9
          return (Gen.crs_text.Item.Number t'8, self)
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
    | .some ch =>
      if (((((Rs.isDigit (Rs.cp ch)) = true) ∨ (ch = '-')) ∨ (ch = '+')) ∨ (ch = '.')) then
        let (t'10, t'11) ← Gen.crs_text.WktParser.number (α := α) self
        self := t'11
        return (Gen.crs_text.Item.Number t'10, self)
      else
        match t'3 with
        | _ =>
          throw "WKT value is not a string, number, or node"
    | _ =>
      match t'3 with
      | _ =>
        throw "WKT value is not a string, number, or node"

partial def Gen.crs_text.WktParser.node {α : Type} [Num α] (self : Gen.crs_text.WktParser) : (Except String ((Gen.crs_text.Node α) × Gen.crs_text.WktParser)) := do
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
  if (match t'5 with | .some ',' | .some ']' => true | _ => false) = true then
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
    let (t'15, t'16) ← Gen.crs_text.WktParser.item (α := α) self
    self := t'16
    values := values.push t'15
    let t'18 := Gen.crs_text.WktParser.skip (α := α) self
    self := t'18
    let (t'19, t'20) := Gen.crs_text.WktParser.peek (α := α) self
    self := t'20
    match t'19 with
    | .some ',' =>
      let (t'21, t'22) := Gen.crs_text.WktParser.bump (α := α) self
      self := t'22
    | .some ']' =>
      let (t'23, t'24) := Gen.crs_text.WktParser.bump (α := α) self
      self := t'24
      break
    | _ =>
      throw ("WKT keyword " ++ keyword ++ " is not closed")
  return (({ keyword := keyword, values := values } : (Gen.crs_text.Node α)), self)

end

def Gen.crs_text.norm {α : Type} [Num α] (name : String) : String := Id.run do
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

def Gen.crs_text.named_factor {α : Type} [Num α] (name : String) : (Except String α) :=
  match (Gen.crs_text.norm (α := α)) name with | "degree" | "degrees" | "deg" => .ok (Gen.crs_text.DEG_TO_RAD (α := α) : α) | "radian" | "radians" | "rad" => .ok (1.0 : α) | "grad" | "grads" | "gon" => .ok ((Num.pi : α) / (200.0 : α)) | "metre" | "meter" | "m" | "unity" => .ok (1.0 : α) | _ => .error ("parameter unit `" ++ name ++ "` is not built")

def Gen.crs_text.scale_quantity {α : Type} [Num α] (value : α) (quantity : Gen.crs_text.Quantity) (factor : α) : (Except String α) := do
  if (¬ ((Num.isFinite factor) = true)) ∨ (Num.eq factor (0.0 : α)) then
    throw "parameter unit is not built"
  let scaled := match quantity with | Gen.crs_text.Quantity.Angle => (value * factor) / (Gen.crs_text.DEG_TO_RAD (α := α) : α) | Gen.crs_text.Quantity.Length | Gen.crs_text.Quantity.Scale => value * factor
  if (Num.isFinite scaled) = true then
    return scaled
  else
    throw "parameter value is not finite"

def Gen.crs_text.apply_json_unit {α : Type} [Num α] (value : α) (quantity : Gen.crs_text.Quantity) (unit : (Gen.crs_text.Value α)) : (Except String α) := do
  let mut t'1 : α := default
  match unit with
  | Gen.crs_text.Value.Number factor =>
    t'1 := factor
  | Gen.crs_text.Value.String name =>
    let t'4 ← (Gen.crs_text.named_factor (α := α)) name
    t'1 := t'4
  | Gen.crs_text.Value.Object object =>
    match (Gen.crs_text.Object.get (α := α) object "conversion_factor").bind (Gen.crs_text.Value.as_f64 (α := α)) with
    | .some factor =>
      t'1 := factor
    | _ =>
      match (Gen.crs_text.Object.get (α := α) object "name").bind (Gen.crs_text.Value.as_str (α := α)) with
      | .some name =>
        let t'6 ← (Gen.crs_text.named_factor (α := α)) name
        t'1 := t'6
      | _ =>
        throw "parameter unit is not built"
  | _ =>
    throw "parameter unit is not built"
  let factor := t'1
  (Gen.crs_text.scale_quantity (α := α)) value quantity factor

def Gen.crs_text.numbers_of {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Array α) :=
  node.values.filterMap (fun (item : (Gen.crs_text.Item α)) => match item with | Gen.crs_text.Item.Number value => some value | _ => none)

def Gen.crs_text.apply_unit {α : Type} [Num α] (value : α) (quantity : Gen.crs_text.Quantity) (unit : (Option (Gen.crs_text.Node α))) : (Except String α) := do
  let .some unit'1 := unit
    | return value
  let t'3 ← Rs.okOr (Rs.getO ((Gen.crs_text.numbers_of (α := α)) unit'1) 0) "parameter unit has no factor"
  let factor := t'3
  (Gen.crs_text.scale_quantity (α := α)) value quantity factor

partial def Gen.crs_text.collect {α : Type} [Num α] (node : (Gen.crs_text.Node α)) (keyword : String) (out : (Array (Gen.crs_text.Node α))) : (Array (Gen.crs_text.Node α)) := Id.run do
  let mut out := out
  if (Rs.eqIgnoreCase node.keyword keyword) = true then
    out := out.push node
  for item in node.values do
    match item with
    | Gen.crs_text.Item.Node child =>
      let t'3 := Gen.crs_text.collect (α := α) child keyword out
      out := t'3
    | _ =>
      pure ()
  return out

def Gen.crs_text.find_all {α : Type} [Num α] (node : (Gen.crs_text.Node α)) (keyword : String) : (Array (Gen.crs_text.Node α)) := Id.run do
  let mut out := #[]
  let t'2 := Gen.crs_text.collect (α := α) node keyword out
  out := t'2
  return out

def Gen.crs_text.find_one {α : Type} [Num α] (node : (Gen.crs_text.Node α)) (keywords : (Array String)) : (Option (Gen.crs_text.Node α)) := Id.run do
  for keyword in keywords do
    let found := (Gen.crs_text.find_all (α := α)) node keyword
    match Rs.getO found 0 with
    | .some first =>
      return some first
    | _ =>
      pure ()
  return none

def Gen.crs_text.ellipsoid_of {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Except String (Gen.crs_text.Shape α)) := do
  let t'1 ← Rs.okOr ((Gen.crs_text.find_one (α := α)) node #["SPHEROID", "ELLIPSOID"]) "CRS has no ellipsoid"
  let spheroid := t'1
  let numbers := (Gen.crs_text.numbers_of (α := α)) spheroid
  let t'2 ← Rs.okOr (Rs.getO numbers 0) "ellipsoid has no semi-major axis"
  let a := t'2
  let rf := Rs.getO numbers (1 : Int)
  Rs.okOr ((Gen.crs_text.Shape.new (α := α)) a rf none) "ellipsoid axes are not usable"

def Gen.crs_text.first_string {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Option String) :=
  node.values.findSome? (fun (item : (Gen.crs_text.Item α)) => match item with | Gen.crs_text.Item.String text => some text | _ => none)

def Gen.crs_text.greenwich {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Except String Unit) := do
  let .some prime := (Gen.crs_text.find_one (α := α)) node #["PRIMEM", "PRIMEMERIDIAN"]
    | return ()
  let .some longitude := Rs.getO ((Gen.crs_text.numbers_of (α := α)) prime) 0
    | return ()
  if (Num.abs longitude) > (1.0e-8 : α) then
    throw ("prime meridian " ++ (Num.disp longitude) ++ " is not built")
  return ()

partial def Gen.crs_text.has_keyword {α : Type} [Num α] (node : (Gen.crs_text.Node α)) (keyword : String) : Bool := Id.run do
  if (Rs.eqIgnoreCase node.keyword keyword) = true then
    return true
  return node.values.any (fun (item : (Gen.crs_text.Item α)) => match item with | Gen.crs_text.Item.Node child => (Gen.crs_text.has_keyword (α := α)) child keyword | _ => false)

def Gen.crs_text.wkt_keyword {α : Type} [Num α] (head : String) : Bool :=
  match Rs.upper head with | "GEOGCS" | "GEOGCRS" | "GEODCRS" | "GEOGRAPHICCRS" | "BASEGEOGCRS" | "BASEGEODCRS" | "PROJCS" | "PROJCRS" | "PROJECTEDCRS" | "BASEPROJCRS" | "BOUNDCRS" | "COMPOUNDCRS" | "VERTCRS" | "VERT_CS" | "VERTICALCRS" | "GEOCCS" | "GEOCENTRICCRS" | "ENGCRS" | "ENGINEERINGCRS" | "TIMECRS" | "DERIVEDPROJCRS" => true | _ => false

def Gen.crs_text.is_wkt_head {α : Type} [Num α] (text : String) : Bool := Id.run do
  let head := String.ofList (Rs.takeWhileA (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.chars text)).toList
  if head.isEmpty = true then
    return false
  let rest := Rs.trimStart (Rs.sliceStr text (Rs.slen head) (Rs.slen text))
  return (Rs.startsWith rest (Rs.pChar '[')) && ((Gen.crs_text.wkt_keyword (α := α)) head)

def Gen.crs_text.trim_bom {α : Type} [Num α] (text : String) : String :=
  Rs.trimStartMatches (Rs.trim text) (Rs.pChar '﻿')

def Gen.crs_text.is_crs_text {α : Type} [Num α] (text : String) : Bool :=
  (let text'1 := (Gen.crs_text.trim_bom (α := α)) text; ((Gen.crs_text.is_wkt_head (α := α)) text'1) || (Rs.startsWith text'1 (Rs.pChar '{')))

def Gen.crs_text.is_derived_projected {α : Type} [Num α] (text : String) : Bool :=
  (let text'1 := (Gen.crs_text.trim_bom (α := α)) text; let head := String.ofList (Rs.takeWhileA (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.chars text'1)).toList; (Rs.eqIgnoreCase head "DERIVEDPROJCRS") && (Rs.startsWith (Rs.trimStart (Rs.sliceStr text'1 (Rs.slen head) (Rs.slen text'1))) (Rs.pChar '[')))

partial def Gen.crs_text.walk_ellipsoid {α : Type} [Num α] (value : (Gen.crs_text.Value α)) (found : (Option (Gen.crs_text.Shape α))) : (Option (Gen.crs_text.Shape α)) := Id.run do
  let mut found := found
  if found.isSome = true then
    return found
  match value with
  | Gen.crs_text.Value.Object object =>
    match (Gen.crs_text.Object.get (α := α) object "semi_major_axis").bind (Gen.crs_text.Value.as_f64 (α := α)) with
    | .some axis =>
      let rf := (Gen.crs_text.Object.get (α := α) object "inverse_flattening").bind (Gen.crs_text.Value.as_f64 (α := α))
      let b := (Gen.crs_text.Object.get (α := α) object "semi_minor_axis").bind (Gen.crs_text.Value.as_f64 (α := α))
      match (Gen.crs_text.Shape.new (α := α)) axis rf b with
      | .some shape =>
        found := some shape
        return found
      | _ =>
        pure ()
    | _ =>
      pure ()
    for (_, child) in object.f0 do
      let t'3 := Gen.crs_text.walk_ellipsoid (α := α) child found
      found := t'3
  | Gen.crs_text.Value.Array items =>
    for item in items do
      let t'6 := Gen.crs_text.walk_ellipsoid (α := α) item found
      found := t'6
  | _ =>
    pure ()
  return found

def Gen.crs_text.json_ellipsoid {α : Type} [Num α] (root : (Gen.crs_text.Object α)) : (Except String (Gen.crs_text.Shape α)) := do
  let mut found := none
  let t'2 := Gen.crs_text.walk_ellipsoid (α := α) (Gen.crs_text.Value.Object root) found
  found := t'2
  Rs.okOr found "CRS has no ellipsoid"

def Gen.crs_text.json_method {α : Type} [Num α] (conversion : (Gen.crs_text.Object α)) : (Except String String) :=
  match Gen.crs_text.Object.get (α := α) conversion "method" with | .some (Gen.crs_text.Value.String text) => .ok text | .some (Gen.crs_text.Value.Object object) => Rs.okOr ((Gen.crs_text.Object.get (α := α) object "name").bind (Gen.crs_text.Value.as_str (α := α))) "conversion method has no name" | _ => .error "conversion method has no name"

def Gen.crs_text.param_key {α : Type} [Num α] (name : String) : (Except String (String × Gen.crs_text.Quantity)) := do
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

def Gen.crs_text.parameter_number {α : Type} [Num α] (node : (Gen.crs_text.Node α)) : (Except String (α × (Option (Gen.crs_text.Node α)))) := do
  let mut number := none
  let mut unit := none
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
  Rs.okOr (Option.map (fun value => (value, unit)) number) "parameter has no value"

def Gen.crs_text.parse_wkt {α : Type} [Num α] (text : String) : (Except String (Gen.crs_text.Node α)) := do
  let mut parser := ({ text := text, index := (0 : Int) } : Gen.crs_text.WktParser)
  let (t'1, t'2) ← Gen.crs_text.WktParser.node (α := α) parser
  parser := t'2
  let node := t'1
  let t'4 := Gen.crs_text.WktParser.skip (α := α) parser
  parser := t'4
  if parser.index ≠ (Rs.slen parser.text) then
    throw "WKT has trailing text"
  return node

end ProjModel
