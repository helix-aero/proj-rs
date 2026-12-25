-- Written by formal/extract from src/iso19111/property.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.property.InvalidValueTypeError where
  key : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.property.ALIAS_KEY {α : Type} [Num α] : String :=
  "alias"

@[nospecialize] def Gen.iso19111.property.DEPRECATED_KEY {α : Type} [Num α] : String :=
  "deprecated"

@[nospecialize] def Gen.iso19111.property.IDENTIFIERS_KEY {α : Type} [Num α] : String :=
  "identifiers"

@[nospecialize] def Gen.iso19111.property.InvalidValueTypeError.for_key {α : Type} [Num α] (key : String) : Gen.iso19111.property.InvalidValueTypeError :=
  ({ key := key } : Gen.iso19111.property.InvalidValueTypeError)

@[nospecialize] def Gen.iso19111.property.NAME_KEY {α : Type} [Num α] : String :=
  "name"

@[nospecialize] def Gen.iso19111.property.REMARKS_KEY {α : Type} [Num α] : String :=
  "remarks"

@[nospecialize] def Gen.iso19111.property.InvalidValueTypeError.fmt {α : Type} [Num α] (self : Gen.iso19111.property.InvalidValueTypeError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ("Invalid value type for " ++ self.key)
  .ok ()
  return f

@[nospecialize] def Gen.iso19111.property.InvalidValueTypeError.key' {α : Type} [Num α] (self : Gen.iso19111.property.InvalidValueTypeError) : String :=
  self.key

end ProjModel
