-- Written by formal/extract from src/compat.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.compat.next_up {α : Type} [Num α] (x : α) : α := Id.run do
  if ((Num.isNan x) = true) ∨ (Num.eq x (Num.infinity : α)) then
    return x
  if Num.eq x (0.0 : α) then
    return (Num.ofBits (1 : Int) : α)
  return x + ((Num.abs x) * (1.1102230246251568e-16 : α))

@[nospecialize] def Gen.compat.next_down {α : Type} [Num α] (x : α) : α :=
  -((Gen.compat.next_up (α := α)) (-x))

@[nospecialize] def Gen.compat.next_up_written {α : Type} [Num α] (x : α) : α := Id.run do
  if ((Num.isNan x) = true) ∨ (Num.eq x (Num.infinity : α)) then
    return x
  if Num.eq x (0.0 : α) then
    return (Num.ofBits (1 : Int) : α)
  let bits := Num.toBits x
  return (Num.ofBits (if x > (0.0 : α) then (bits + (1 : Int)) else (bits - (1 : Int))) : α)

end ProjModel
