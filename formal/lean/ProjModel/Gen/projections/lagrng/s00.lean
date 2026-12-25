-- Written by formal/extract from src/projections/lagrng.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.lagrng.Lagrange (α : Type) where
  a1 : α
  a2 : α
  hrw : α
  hw : α
  rw : α
  w : α
deriving Inhabited

@[nospecialize] def Gen.projections.lagrng.TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.lagrng.KEYS {α : Type} [Num α] : (Array String) :=
  #["W", "lat_1"]

@[nospecialize] def Gen.projections.lagrng.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "lagrng" then (some (Gen.projections.lagrng.KEYS (α := α) : (Array String))) else none

end ProjModel
