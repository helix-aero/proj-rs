-- Written by formal/extract from src/projections/ellip.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.ellip.Gstmerc (α : Type) where
  c : α
  n1 : α
  n2 : α
  ys : α
  e : α
deriving Inhabited

structure Gen.projections.ellip.Somerc (α : Type) where
  k : α
  c : α
  hlf_e : α
  kr : α
  cosp0 : α
  sinp0 : α
  e : α
  rone_es : α
deriving Inhabited

@[nospecialize] def Gen.projections.ellip.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if (name = "somerc") ∨ (name = "gstmerc") then (some #[]) else none

end ProjModel
