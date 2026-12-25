-- Written by formal/extract from src/projections/lcca.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.lcca.Lcca (α : Type) where
  meridian : (Gen.projmath.Meridian α)
  r0 : α
  cone : α
  m0 : α
  c_coeff : α
  k0 : α
deriving Inhabited

@[nospecialize] def Gen.projections.lcca.DEL_TOL {α : Type} [Num α] : α :=
  (1.0e-12 : α)

@[nospecialize] def Gen.projections.lcca.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "lcca" then (some #["lat_1", "lat_2"]) else none

end ProjModel
