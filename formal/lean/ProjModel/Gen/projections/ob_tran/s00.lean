-- Written by formal/extract from src/projections/ob_tran.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ob_tran.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

@[nospecialize] def Gen.projections.ob_tran.atan2_small {α : Type} [Num α] (y : α) (x : α) : α :=
  if ((Num.abs y) < (1.0e-50 : α)) ∧ ((Num.abs x) < (1.0e-50 : α)) then (0.0 : α) else (Num.atan2 y x)

structure Gen.projections.ob_tran.Same where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.ob_tran.Same.lam0 {α : Type} [Num α] (self : Gen.projections.ob_tran.Same) : α :=
  (0.0 : α)

@[nospecialize] def Gen.projections.ob_tran.TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.ob_tran.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "ob_tran" then (some #["o_proj", "o_lat_p", "o_lon_p", "o_alpha", "o_lon_c", "o_lat_c",
    "o_lon_1", "o_lat_1", "o_lon_2", "o_lat_2"]) else none

end ProjModel
