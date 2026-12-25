-- Written by formal/extract from src/projections/hourglass.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.hourglass.Hourglass (α : Type) where
  n : α
  np1 : α
  sqrts : α
  l : α
  l_nm1_n : α
  l_1mn : α
  qp : α
  outinvalid : Int
  ellips : Bool
  en : α
  e : α
  es : α
  one_es : α
deriving Inhabited

@[nospecialize] def Gen.projections.hourglass.LAM_SLOP {α : Type} [Num α] : α :=
  (1.0e-7 : α)

@[nospecialize] def Gen.projections.hourglass.ORIGIN_Y {α : Type} [Num α] : α :=
  (1.0e-8 : α)

@[nospecialize] def Gen.projections.hourglass.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "hourglass" then (some #["n", "s", "outinvalid"]) else none

end ProjModel
