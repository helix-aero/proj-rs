-- Written by formal/extract from src/projections/ocea.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.ocea.Ocea (α : Type) where
  rok : α
  rtk : α
  sinphi : α
  cosphi : α
deriving Inhabited

@[nospecialize] def Gen.projections.ocea.KEYS {α : Type} [Num α] : (Array String) :=
  #["alpha", "lonc", "lat_1", "lat_2", "lon_1", "lon_2"]

@[nospecialize] def Gen.projections.ocea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "ocea" then (some (Gen.projections.ocea.KEYS (α := α) : (Array String))) else none

end ProjModel
