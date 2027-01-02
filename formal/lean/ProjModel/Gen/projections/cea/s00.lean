-- Written by formal/extract from src/projections/cea.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.cea.Cea (α : Type) where
  k0 : α
  ellips : Bool
  e : α
  n : α
  es : α
  one_es : α
  qp : α
deriving Inhabited

@[nospecialize] def Gen.projections.cea.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.cea.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_ts"]

@[nospecialize] def Gen.projections.cea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "cea" then (some (Gen.projections.cea.KEYS (α := α) : (Array String))) else none

end ProjModel
