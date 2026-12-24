-- Written by formal/extract from src/iso19111/property.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.property

def ALIAS_KEY {α : Type} [Num α] : String :=
  "alias"

def DEPRECATED_KEY {α : Type} [Num α] : String :=
  "deprecated"

def IDENTIFIERS_KEY {α : Type} [Num α] : String :=
  "identifiers"

structure InvalidValueTypeError where
  key : String
deriving Inhabited, Repr, DecidableEq

def InvalidValueTypeError.fmt {α : Type} [Num α] (self : Gen.iso19111.property.InvalidValueTypeError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ("Invalid value type for " ++ self.key)
  .ok ()
  return f

def InvalidValueTypeError.for_key {α : Type} [Num α] (key : String) : Gen.iso19111.property.InvalidValueTypeError :=
  ({ key := key } : Gen.iso19111.property.InvalidValueTypeError)

def InvalidValueTypeError.key' {α : Type} [Num α] (self : Gen.iso19111.property.InvalidValueTypeError) : String :=
  self.key

def NAME_KEY {α : Type} [Num α] : String :=
  "name"

inductive PropertyValue where
  | Text (f0 : String)
  | Bool (f0 : _root_.Bool)
  | Integer (f0 : Int)
  | Citation (f0 : Gen.iso19111.metadata.Citation)
  | Identifier (f0 : Gen.iso19111.model.Identifier)
  | Array (f0 : (_root_.Array Gen.iso19111.property.PropertyValue))
deriving Inhabited

structure PropertyMap where
  entries : (Array (String × Gen.iso19111.property.PropertyValue))
deriving Inhabited, Repr, DecidableEq

def PropertyMap.get {α : Type} [Num α] (self : Gen.iso19111.property.PropertyMap) (key : String) : (Option Gen.iso19111.property.PropertyValue) :=
  Option.map (fun ((_, value) : (String × Gen.iso19111.property.PropertyValue)) => value) (self.entries.find? (fun ((stored, _) : (String × Gen.iso19111.property.PropertyValue)) => decide (stored = key)))

def PropertyMap.new {α : Type} [Num α] : Gen.iso19111.property.PropertyMap :=
  (default : Gen.iso19111.property.PropertyMap)

def REMARKS_KEY {α : Type} [Num α] : String :=
  "remarks"

end Gen.iso19111.property

end ProjModel
