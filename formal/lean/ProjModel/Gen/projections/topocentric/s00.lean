-- Written by formal/extract from src/projections/topocentric.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.topocentric.Topo (α : Type) where
  x0 : α
  y0 : α
  z0 : α
  sinphi : α
  cosphi : α
  sinlam : α
  coslam : α
deriving Inhabited

@[nospecialize] def Gen.projections.topocentric.Topo.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) : (α × α) :=
  ((1.0 : α), (0.0 : α))

@[nospecialize] def Gen.projections.topocentric.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "topocentric" then (some #["X_0", "Y_0", "Z_0", "h_0"]) else none

end ProjModel
