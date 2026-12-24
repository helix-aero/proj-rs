-- Written by formal/extract from src/crs_text.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.crs_text

def DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

structure JsonParser where
  bytes : (Array Int)
  index : Int
deriving Inhabited, Repr, DecidableEq

def JsonParser.skip {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : Gen.crs_text.JsonParser := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isAsciiWs x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
  return self

def JsonParser.peek {α : Type} [Num α] (self : Gen.crs_text.JsonParser) : ((Option Int) × Gen.crs_text.JsonParser) := Id.run do
  let mut self := self
  let t'2 := Gen.crs_text.JsonParser.skip (α := α) self
  self := t'2
  return (Rs.getO self.bytes self.index, self)

def JsonParser.eat {α : Type} [Num α] (self : Gen.crs_text.JsonParser) (expected : Int) : (Except String Gen.crs_text.JsonParser) := do
  let mut self := self
  let (t'1, t'2) := Gen.crs_text.JsonParser.peek (α := α) self
  self := t'2
  if t'1 = (some expected) then
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.JsonParser)
    return self
  else
    throw "PROJJSON syntax is not valid"

inductive Quantity where
  | Angle
  | Length
  | Scale
deriving Inhabited, Repr, DecidableEq
def Quantity.toIdx : Quantity → Int
  | .Angle => 0
  | .Length => 1
  | .Scale => 2

structure Shape (α : Type) where
  a : α
  rf : (Option α)
  b : (Option α)
deriving Inhabited

def Shape.new {α : Type} [Num α] (a : α) (rf : (Option α)) (b : (Option α)) : (Option (Gen.crs_text.Shape α)) := Id.run do
  if (¬ ((Num.isFinite a) = true)) ∨ (a ≤ (0.0 : α)) then
    return none
  if (rf.isNone = true) ∧ (b.isNone = true) then
    return none
  return some ({ a := a, rf := rf, b := b } : (Gen.crs_text.Shape α))

structure WktParser where
  text : String
  index : Int
deriving Inhabited, Repr, DecidableEq

def WktParser.bump {α : Type} [Num α] (self : Gen.crs_text.WktParser) : ((Option Char) × Gen.crs_text.WktParser) := Id.run do
  let mut self := self
  let some t'1 := Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0
    | return (none, self)
  let ch := t'1
  self := ({ self with index := self.index + (Int.ofNat ch.utf8Size) } : Gen.crs_text.WktParser)
  return (some ch, self)

def WktParser.skip {α : Type} [Num α] (self : Gen.crs_text.WktParser) : Gen.crs_text.WktParser := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (ch : Char) => Rs.isAsciiWs (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.crs_text.WktParser)
  return self

def WktParser.number {α : Type} [Num α] (self : Gen.crs_text.WktParser) : (Except String (α × Gen.crs_text.WktParser)) := do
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

def WktParser.peek {α : Type} [Num α] (self : Gen.crs_text.WktParser) : ((Option Char) × Gen.crs_text.WktParser) := Id.run do
  let mut self := self
  let t'2 := Gen.crs_text.WktParser.skip (α := α) self
  self := t'2
  return (Rs.getO (Rs.chars (Rs.sliceStr self.text self.index (Rs.slen self.text))) 0, self)

def WktParser.string {α : Type} [Num α] (self : Gen.crs_text.WktParser) : (Except String (String × Gen.crs_text.WktParser)) := do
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

def wkt_keyword {α : Type} [Num α] (head : String) : Bool :=
  match Rs.upper head with | "GEOGCS" | "GEOGCRS" | "GEODCRS" | "GEOGRAPHICCRS" | "BASEGEOGCRS" | "BASEGEODCRS" | "PROJCS" | "PROJCRS" | "PROJECTEDCRS" | "BASEPROJCRS" | "BOUNDCRS" | "COMPOUNDCRS" | "VERTCRS" | "VERT_CS" | "VERTICALCRS" | "GEOCCS" | "GEOCENTRICCRS" | "ENGCRS" | "ENGINEERINGCRS" | "TIMECRS" | "DERIVEDPROJCRS" => true | _ => false

def is_wkt_head {α : Type} [Num α] (text : String) : Bool := Id.run do
  let head := String.ofList (Rs.takeWhileA (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.chars text)).toList
  if head.isEmpty = true then
    return false
  let rest := Rs.trimStart (Rs.sliceStr text (Rs.slen head) (Rs.slen text))
  return (Rs.startsWith rest (Rs.pChar '[')) && ((Gen.crs_text.wkt_keyword (α := α)) head)

def trim_bom {α : Type} [Num α] (text : String) : String :=
  Rs.trimStartMatches (Rs.trim text) (Rs.pChar '﻿')

def is_crs_text {α : Type} [Num α] (text : String) : Bool :=
  (let text := (Gen.crs_text.trim_bom (α := α)) text; ((Gen.crs_text.is_wkt_head (α := α)) text) || (Rs.startsWith text (Rs.pChar '{')))

def is_derived_projected {α : Type} [Num α] (text : String) : Bool :=
  (let text := (Gen.crs_text.trim_bom (α := α)) text; let head := String.ofList (Rs.takeWhileA (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.chars text)).toList; (Rs.eqIgnoreCase head "DERIVEDPROJCRS") && (Rs.startsWith (Rs.trimStart (Rs.sliceStr text (Rs.slen head) (Rs.slen text))) (Rs.pChar '[')))

def norm {α : Type} [Num α] (name : String) : String := Id.run do
  let mut out : String := ""
  let mut space := false
  for ch in Rs.chars name do
    let ch := if (ch = '_') ∨ (ch = '-') then ' ' else (Rs.lowerC ch)
    if (Rs.isAsciiWs (Rs.cp ch)) = true then
      if (¬ (space = true)) ∧ (¬ (out.isEmpty = true)) then
        out := out.push ' '
      space := true
    else
      space := false
      out := out.push ch
  return out

def named_factor {α : Type} [Num α] (name : String) : (Except String α) :=
  match (Gen.crs_text.norm (α := α)) name with | "degree" | "degrees" | "deg" => .ok (Gen.crs_text.DEG_TO_RAD (α := α) : α) | "radian" | "radians" | "rad" => .ok (1.0 : α) | "grad" | "grads" | "gon" => .ok ((Num.pi : α) / (200.0 : α)) | "metre" | "meter" | "m" | "unity" => .ok (1.0 : α) | _ => .error ("parameter unit `" ++ name ++ "` is not built")

def param_key {α : Type} [Num α] (name : String) : (Except String (String × Gen.crs_text.Quantity)) := do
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

def scale_quantity {α : Type} [Num α] (value : α) (quantity : Gen.crs_text.Quantity) (factor : α) : (Except String α) := do
  if (¬ ((Num.isFinite factor) = true)) ∨ (Num.eq factor (0.0 : α)) then
    throw "parameter unit is not built"
  let scaled := match quantity with | Gen.crs_text.Quantity.Angle => (value * factor) / (Gen.crs_text.DEG_TO_RAD (α := α) : α) | Gen.crs_text.Quantity.Length | Gen.crs_text.Quantity.Scale => value * factor
  if (Num.isFinite scaled) = true then
    return scaled
  else
    throw "parameter value is not finite"

end Gen.crs_text

end ProjModel
