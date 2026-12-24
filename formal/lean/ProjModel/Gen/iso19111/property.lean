-- Written by formal/extract from src/iso19111/property.rs. Do not edit.
import ProjModel.Base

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

def InvalidValueTypeError.for_key {α : Type} [Num α] (key : String) : Gen.iso19111.property.InvalidValueTypeError :=
  ({ key := key } : Gen.iso19111.property.InvalidValueTypeError)

def InvalidValueTypeError.key' {α : Type} [Num α] (self : Gen.iso19111.property.InvalidValueTypeError) : String :=
  self.key

def NAME_KEY {α : Type} [Num α] : String :=
  "name"

def REMARKS_KEY {α : Type} [Num α] : String :=
  "remarks"

end Gen.iso19111.property

end ProjModel
