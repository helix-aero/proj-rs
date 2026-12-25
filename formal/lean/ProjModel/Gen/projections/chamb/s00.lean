-- Written by formal/extract from src/projections/chamb.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.chamb.Station (α : Type) where
  phi : α
  lam : α
  cosphi : α
  sinphi : α
  distance : α
  azimuth : α
  x : α
  y : α
deriving Inhabited

structure Gen.projections.chamb.Chamb (α : Type) where
  station : (Array (Gen.projections.chamb.Station α))
  x : α
  y : α
  beta_1 : α
  beta_2 : α
deriving Inhabited

@[nospecialize] def Gen.projections.chamb.THIRD {α : Type} [Num α] : α :=
  (1.0 : α) / (3.0 : α)

@[nospecialize] def Gen.projections.chamb.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

@[nospecialize] def Gen.projections.chamb.TOL {α : Type} [Num α] : α :=
  (1.0e-9 : α)

@[nospecialize] def Gen.projections.chamb.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "chamb" then (some #["lat_1", "lon_1", "lat_2", "lon_2", "lat_3", "lon_3"]) else none

end ProjModel
