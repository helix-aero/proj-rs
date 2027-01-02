-- Written by formal/extract from src/projections/eqdc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.eqdc.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

structure Gen.projections.eqdc.Eqdc (α : Type) where
  n : α
  rho0 : α
  c : α
  meridian : (Option (Gen.projmath.Meridian α))
deriving Inhabited

@[nospecialize] def Gen.projections.eqdc.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lat_2"]

end ProjModel
