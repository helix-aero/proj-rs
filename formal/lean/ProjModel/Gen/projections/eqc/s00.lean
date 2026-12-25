-- Written by formal/extract from src/projections/eqc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.eqc.Eqc (α : Type) where
  rc : α
  phi0 : α
  meridian : (Option (Gen.projmath.Meridian α))
  origin : α
deriving Inhabited

@[nospecialize] def Gen.projections.eqc.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_ts"]

end ProjModel
