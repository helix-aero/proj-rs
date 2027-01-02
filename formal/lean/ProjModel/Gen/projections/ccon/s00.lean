-- Written by formal/extract from src/projections/ccon.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.ccon.Ccon (α : Type) where
  phi1 : α
  cot_phi1 : α
  sin_phi1 : α
deriving Inhabited

@[nospecialize] def Gen.projections.ccon.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.ccon.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "ccon" then (some #["lat_1"]) else none

end ProjModel
