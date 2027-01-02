-- Written by formal/extract from src/projections/aea.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.aea.Aea (α : Type) where
  ellips : Bool
  cone_n : α
  n2 : α
  c : α
  dd : α
  rho0 : α
  ec : α
  qp : α
  e : α
  es : α
  one_es : α
  third_n : α
deriving Inhabited

@[nospecialize] def Gen.projections.aea.TOL7 {α : Type} [Num α] : α :=
  (1.0e-7 : α)

@[nospecialize] def Gen.projections.aea.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.aea.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lat_2", "south"]

end ProjModel
