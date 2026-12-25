-- Written by formal/extract from src/projections/tmerczoned.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.tmerczoned.trunc_i32 {α : Type} [Num α] (value : α) : Int := Id.run do
  if ¬ ((Num.isFinite value) = true) then
    return (0 : Int)
  let truncated := Num.trunc value
  if (truncated < (Num.ofInt ((-(2 ^ 31)) : Int) : α)) ∨ (truncated > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    return (0 : Int)
  return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) truncated

@[nospecialize] def Gen.projections.tmerczoned.KEYS {α : Type} [Num α] : (Array String) :=
  #["width"]

@[nospecialize] def Gen.projections.tmerczoned.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "tmerczoned" then (some (Gen.projections.tmerczoned.KEYS (α := α) : (Array String))) else none

end ProjModel
