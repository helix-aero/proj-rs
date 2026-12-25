-- Written by formal/extract from src/projections/bonne.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.bonne.Bonne (α : Type) where
  phi1 : α
  am1 : α
  m1 : α
  es : α
  meridian : (Option (Gen.projmath.Meridian α))
deriving Inhabited

@[nospecialize] def Gen.projections.bonne.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.bonne.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1"]

end ProjModel
