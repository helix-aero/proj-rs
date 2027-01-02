-- Written by formal/extract from src/names.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

mutual

structure Gen.names.LocalName where
  name : String
  scope : Gen.names.NameSpace

structure Gen.names.NameSpace where
  name : (Option Gen.names.LocalName)
  separator : String

end

instance Gen.names.NameSpace.instInhabited : Inhabited Gen.names.NameSpace := ⟨⟨default, default⟩⟩
instance Gen.names.LocalName.instInhabited : Inhabited Gen.names.LocalName := ⟨⟨default, default⟩⟩

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.names.LocalName.beq.Cycle (α : Type) [Num α] where
  names_LocalName_beq : ∀ (a b : Gen.names.LocalName), Bool
  names_NameSpace_beq : ∀ (a b : Gen.names.NameSpace), Bool

@[nospecialize] def Gen.names.LocalName.beq.once {α : Type} [Num α] (rec' : Unit → Gen.names.LocalName.beq.Cycle α) (a b : Gen.names.LocalName) : Bool :=
  (decide (a.name = b.name)) && ((rec' ()).names_NameSpace_beq a.scope b.scope)

@[nospecialize] def Gen.names.NameSpace.beq.once {α : Type} [Num α] (rec' : Unit → Gen.names.LocalName.beq.Cycle α) (a b : Gen.names.NameSpace) : Bool :=
  (match a.name, b.name with | some x, some y => ((rec' ()).names_LocalName_beq x y) | none, none => true | _, _ => false) && (decide (a.separator = b.separator))

@[nospecialize] def Gen.names.LocalName.beq.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.names.LocalName.beq.Cycle α :=
  match n with
  | 0 => fun _ => {
      names_LocalName_beq := fun a b => default
      names_NameSpace_beq := fun a b => default
    }
  | n + 1 => fun _ => {
      names_LocalName_beq := fun a b => Gen.names.LocalName.beq.once (α := α) (Gen.names.LocalName.beq.deep (α := α) n) a b
      names_NameSpace_beq := fun a b => Gen.names.NameSpace.beq.once (α := α) (Gen.names.LocalName.beq.deep (α := α) n) a b
    }

@[nospecialize] def Gen.names.LocalName.beq {α : Type} [Num α] (a b : Gen.names.LocalName) : Bool :=
  Gen.names.LocalName.beq.once (α := α) (Gen.names.LocalName.beq.deep (α := α) Rs.loopFuel) a b

@[nospecialize] def Gen.names.NameSpace.beq {α : Type} [Num α] (a b : Gen.names.NameSpace) : Bool :=
  Gen.names.NameSpace.beq.once (α := α) (Gen.names.LocalName.beq.deep (α := α) Rs.loopFuel) a b

@[nospecialize] def Gen.names.LocalName.fmt {α : Type} [Num α] (self : Gen.names.LocalName) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ self.name
  .ok ()
  return f

@[nospecialize] def Gen.names.LocalName.name' {α : Type} [Num α] (self : Gen.names.LocalName) : String :=
  self.name

@[nospecialize] def Gen.names.NameSpace.global {α : Type} [Num α] : Gen.names.NameSpace :=
  ({ name := none, separator := "/" } : Gen.names.NameSpace)

@[nospecialize] def Gen.names.LocalName.new {α : Type} [Num α] (name : String) (scope : (Option Gen.names.NameSpace)) : Gen.names.LocalName :=
  ({ name := name, scope := scope.getD (Gen.names.NameSpace.global (α := α)) } : Gen.names.LocalName)

@[nospecialize] def Gen.names.LocalName.scope' {α : Type} [Num α] (self : Gen.names.LocalName) : Gen.names.NameSpace :=
  self.scope

@[nospecialize] def Gen.names.NameSpace.is_global {α : Type} [Num α] (self : Gen.names.NameSpace) : Bool :=
  self.name.isNone

@[nospecialize] def Gen.names.NameSpace.name' {α : Type} [Num α] (self : Gen.names.NameSpace) : Gen.names.LocalName :=
  match self.name with | some name => name | none => ({ name := "global", scope := Gen.names.NameSpace.global (α := α) } : Gen.names.LocalName)

@[nospecialize] def Gen.names.NameSpace.separator' {α : Type} [Num α] (self : Gen.names.NameSpace) : String :=
  self.separator

@[nospecialize] def Gen.names.LocalName.to_fully_qualified_name.once {α : Type} [Num α] (rec' : ∀ (self : Gen.names.LocalName), Gen.names.LocalName) (self : Gen.names.LocalName) : Gen.names.LocalName := Id.run do
  if (Gen.names.NameSpace.is_global (α := α) self.scope) = true then
    return self
  let parent := rec' (Gen.names.NameSpace.name' (α := α) self.scope)
  let joined := ((Gen.names.LocalName.fmt (α := α) parent "").toOption.getD "") ++ (Gen.names.NameSpace.separator' (α := α) self.scope) ++ self.name
  return ({ name := joined, scope := Gen.names.NameSpace.global (α := α) } : Gen.names.LocalName)

@[nospecialize] def Gen.names.LocalName.to_fully_qualified_name.deep {α : Type} [Num α] (n : Nat) : ∀ (self : Gen.names.LocalName), Gen.names.LocalName :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.names.LocalName.to_fully_qualified_name.once (α := α) (Gen.names.LocalName.to_fully_qualified_name.deep (α := α) n) self

@[nospecialize] def Gen.names.LocalName.to_fully_qualified_name {α : Type} [Num α] (self : Gen.names.LocalName) : Gen.names.LocalName :=
  Gen.names.LocalName.to_fully_qualified_name.once (α := α) (Gen.names.LocalName.to_fully_qualified_name.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.names.NameSpace.new {α : Type} [Num α] (name : Gen.names.LocalName) (separator : String) : Gen.names.NameSpace :=
  ({ name := some name, separator := separator } : Gen.names.NameSpace)

end ProjModel
