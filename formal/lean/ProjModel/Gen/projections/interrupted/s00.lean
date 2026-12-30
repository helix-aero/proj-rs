-- Written by formal/extract from src/projections/interrupted.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.interrupted.gore_index {α : Type} [Num α] (borders : (Array α)) (value : α) : (Option Int) :=
  (borders.findIdx? (fun (border : α) => decide (value ≤ border))).map Int.ofNat

@[nospecialize] def Gen.projections.interrupted.format_f64 {α : Type} [Num α] (value : α) : String :=
  Rs.debugF value

structure Gen.projections.interrupted.Layout (α : Type) where
  lam_borders : (Array α)
  lam_centers : (Array α)
  x_borders : (Array α)
  x_centers : (Array α)
deriving Inhabited

@[nospecialize] def Gen.projections.interrupted.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "interrupted" then (some #["base", "gores"]) else none

end ProjModel
