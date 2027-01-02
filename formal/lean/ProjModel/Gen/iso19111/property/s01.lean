-- Written by formal/extract from src/iso19111/property.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.metadata.s00
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.property.PropertyValue where
  | Text (f0 : String)
  | Bool (f0 : _root_.Bool)
  | Integer (f0 : Int)
  | Citation (f0 : Gen.iso19111.metadata.Citation)
  | Identifier (f0 : Gen.iso19111.model.Identifier)
  | Array (f0 : (_root_.Array Gen.iso19111.property.PropertyValue))

instance Gen.iso19111.property.PropertyValue.instInhabited : Inhabited Gen.iso19111.property.PropertyValue := ⟨.Text default⟩

structure Gen.iso19111.property.PropertyMap where
  entries : (Array (String × Gen.iso19111.property.PropertyValue))
deriving Inhabited

@[nospecialize] def Gen.iso19111.property.PropertyMap.get {α : Type} [Num α] (self : Gen.iso19111.property.PropertyMap) (key : String) : (Option Gen.iso19111.property.PropertyValue) :=
  Option.map (fun ((_, value) : (String × Gen.iso19111.property.PropertyValue)) => value) (self.entries.find? (fun ((stored, _) : (String × Gen.iso19111.property.PropertyValue)) => decide (stored = key)))

@[nospecialize] def Gen.iso19111.property.PropertyValue.beq.once {α : Type} [Num α] (rec' : ∀ (a b : Gen.iso19111.property.PropertyValue), _root_.Bool) (a b : Gen.iso19111.property.PropertyValue) : _root_.Bool :=
  match a, b with
  | .Text x0, .Text y0 => (decide (x0 = y0))
  | .Bool x0, .Bool y0 => (decide (x0 = y0))
  | .Integer x0, .Integer y0 => (decide (x0 = y0))
  | .Citation x0, .Citation y0 => (decide (x0 = y0))
  | .Identifier x0, .Identifier y0 => (decide (x0 = y0))
  | .Array x0, .Array y0 => (x0.size == y0.size && (x0.zip y0).all fun x => (rec' x.1 x.2))
  | _, _ => false

@[nospecialize] def Gen.iso19111.property.PropertyValue.beq.deep {α : Type} [Num α] (n : Nat) : ∀ (a b : Gen.iso19111.property.PropertyValue), _root_.Bool :=
  match n with
  | 0 => fun a b => default
  | n + 1 => fun a b => Gen.iso19111.property.PropertyValue.beq.once (α := α) (Gen.iso19111.property.PropertyValue.beq.deep (α := α) n) a b

@[nospecialize] def Gen.iso19111.property.PropertyValue.beq {α : Type} [Num α] (a b : Gen.iso19111.property.PropertyValue) : _root_.Bool :=
  Gen.iso19111.property.PropertyValue.beq.once (α := α) (Gen.iso19111.property.PropertyValue.beq.deep (α := α) Rs.loopFuel) a b

@[nospecialize] def Gen.iso19111.property.PropertyMap.beq {α : Type} [Num α] (a b : Gen.iso19111.property.PropertyMap) : Bool :=
  (a.entries.size == b.entries.size && (a.entries.zip b.entries).all fun x => ((decide (x.1.1 = x.2.1)) && (Gen.iso19111.property.PropertyValue.beq (α := α) x.1.2 x.2.2)))

@[nospecialize] def Gen.iso19111.property.PropertyMap.new {α : Type} [Num α] : Gen.iso19111.property.PropertyMap :=
  (default : Gen.iso19111.property.PropertyMap)

@[nospecialize] def Gen.iso19111.property.PropertyMap.set {α : Type} [Num α] (self : Gen.iso19111.property.PropertyMap) (key : String) (value : Gen.iso19111.property.PropertyValue) : (Gen.iso19111.property.PropertyMap × Gen.iso19111.property.PropertyMap) := Id.run do
  let mut self := self
  for index in Rs.rangeI (0 : Int) (Int.ofNat self.entries.size) do
    if (Rs.idx self.entries index).1 = key then
      self := ({ self with entries := Rs.setIdx self.entries index ((Rs.idx self.entries index).1, value) } : Gen.iso19111.property.PropertyMap)
      return (self, self)
  self := ({ self with entries := self.entries.push (key, value) } : Gen.iso19111.property.PropertyMap)
  return (self, self)

end ProjModel
