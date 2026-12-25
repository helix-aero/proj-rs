-- Written by formal/extract from src/projections/oea.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.oea.Oea (α : Type) where
  theta : α
  m : α
  n : α
  two_r_m : α
  two_r_n : α
  rm : α
  rn : α
  hm : α
  hn : α
  cp0 : α
  sp0 : α
deriving Inhabited

@[nospecialize] def Gen.projections.oea.KEYS {α : Type} [Num α] : (Array String) :=
  #["n", "m", "theta"]

@[nospecialize] def Gen.projections.oea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "oea" then (some (Gen.projections.oea.KEYS (α := α) : (Array String))) else none

end ProjModel
