-- Written by formal/extract from src/projections/models/json.rs. Do not edit.
import ProjModel.Text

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

def Gen.projections.models.json.Value.as_array {α : Type} [Num α] (self : (Gen.projections.models.json.Value α)) : (Option (_root_.Array (Gen.projections.models.json.Value α))) :=
  match self with | Gen.projections.models.json.Value.Array items => some items | _ => none

def Gen.projections.models.json.Value.as_object {α : Type} [Num α] (self : (Gen.projections.models.json.Value α)) : (Option (_root_.Array (_root_.String × (Gen.projections.models.json.Value α)))) :=
  match self with | Gen.projections.models.json.Value.Object map => some map | _ => none

def Gen.projections.models.json.Value.as_str {α : Type} [Num α] (self : (Gen.projections.models.json.Value α)) : (Option _root_.String) :=
  match self with | Gen.projections.models.json.Value.String text => some text | _ => none

def Gen.projections.models.json.Value.as_f64 {α : Type} [Num α] (self : (Gen.projections.models.json.Value α)) : (Option α) :=
  match self with | Gen.projections.models.json.Value.Number value => some value | _ => none

def Gen.projections.models.json.MAX_DEPTH {α : Type} [Num α] : Int :=
  (64 : Int)

structure Gen.projections.models.json.Parser where
  bytes : (Array Int)
  index : Int
deriving Inhabited, Repr, DecidableEq

def Gen.projections.models.json.Parser.skip {α : Type} [Num α] (self : Gen.projections.models.json.Parser) : Gen.projections.models.json.Parser := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isAsciiWs x__) (Rs.getO self.bytes self.index)).getD false) = true) then break
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
  return self

def Gen.projections.models.json.Parser.peek {α : Type} [Num α] (self : Gen.projections.models.json.Parser) : ((Option Int) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let t'2 := Gen.projections.models.json.Parser.skip (α := α) self
  self := t'2
  return (Rs.getO self.bytes self.index, self)

def Gen.projections.models.json.Parser.eat {α : Type} [Num α] (self : Gen.projections.models.json.Parser) (expected : Int) : ((Option Unit) × Gen.projections.models.json.Parser) := Id.run do
  let mut self := self
  let (t'1, t'2) := Gen.projections.models.json.Parser.peek (α := α) self
  self := t'2
  if t'1 = expected then
    self := ({ self with index := self.index + (1 : Int) } : Gen.projections.models.json.Parser)
    return (some (), self)
  else
    return (none, self)

def Gen.projections.models.json.Parser.literal {α : Type} [Num α] (self : Gen.projections.models.json.Parser) (text : (Array Int)) (value : (Gen.projections.models.json.Value α)) : ((Option (Gen.projections.models.json.Value α)) × Gen.projections.models.json.Parser) := Id.run do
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

def Gen.projections.models.json.arr {α : Type} [Num α] (map : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Option (Array (Gen.projections.models.json.Value α))) := do
  let t'1 ← Rs.mapGet map key
  Gen.projections.models.json.Value.as_array (α := α) t'1

def Gen.projections.models.json.opt_str {α : Type} [Num α] (map : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Option String) :=
  (Rs.mapGet map key).bind (Gen.projections.models.json.Value.as_str (α := α))

def Gen.projections.models.json.req_str {α : Type} [Num α] (map : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Option String) := do
  let t'1 ← Rs.mapGet map key
  Gen.projections.models.json.Value.as_str (α := α) t'1

end ProjModel
