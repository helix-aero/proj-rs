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

mutual

@[nospecialize] partial def Gen.names.LocalName.beq {α : Type} [Num α] (a b : Gen.names.LocalName) : Bool :=
  (decide (a.name = b.name)) && (Gen.names.NameSpace.beq (α := α) a.scope b.scope)

@[nospecialize] partial def Gen.names.NameSpace.beq {α : Type} [Num α] (a b : Gen.names.NameSpace) : Bool :=
  (match a.name, b.name with | some x, some y => (Gen.names.LocalName.beq (α := α) x y) | none, none => true | _, _ => false) && (decide (a.separator = b.separator))

end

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

@[nospecialize] partial def Gen.names.LocalName.to_fully_qualified_name {α : Type} [Num α] (self : Gen.names.LocalName) : Gen.names.LocalName := Id.run do
  if (Gen.names.NameSpace.is_global (α := α) self.scope) = true then
    return self
  let parent := Gen.names.LocalName.to_fully_qualified_name (α := α) (Gen.names.NameSpace.name' (α := α) self.scope)
  let joined := ((Gen.names.LocalName.fmt (α := α) parent "").toOption.getD "") ++ (Gen.names.NameSpace.separator' (α := α) self.scope) ++ self.name
  return ({ name := joined, scope := Gen.names.NameSpace.global (α := α) } : Gen.names.LocalName)

@[nospecialize] def Gen.names.NameSpace.new {α : Type} [Num α] (name : Gen.names.LocalName) (separator : String) : Gen.names.NameSpace :=
  ({ name := some name, separator := separator } : Gen.names.NameSpace)

end ProjModel
