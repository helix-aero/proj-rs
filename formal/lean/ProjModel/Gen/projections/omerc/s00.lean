-- Written by formal/extract from src/projections/omerc.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.omerc.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

structure Gen.projections.omerc.Omerc (α : Type) where
  a : α
  b : α
  e_coef : α
  ar_b : α
  br_a : α
  r_b : α
  singam : α
  cosgam : α
  sinrot : α
  cosrot : α
  v_pole_n : α
  v_pole_s : α
  u_0 : α
  no_rot : Bool
  ecc : α
deriving Inhabited

@[nospecialize] def Gen.projections.omerc.TOL {α : Type} [Num α] : α :=
  (1.0e-7 : α)

@[nospecialize] def Gen.projections.omerc.KEYS {α : Type} [Num α] : (Array String) :=
  #["alpha", "gamma", "no_off", "no_uoff", "no_rot", "lonc",
    "lon_1", "lat_1", "lon_2", "lat_2"]

@[nospecialize] def Gen.projections.omerc.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "omerc" then (some (Gen.projections.omerc.KEYS (α := α) : (Array String))) else none

end ProjModel
