-- Written by formal/extract from src/projections/geos.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.geos.Geos (α : Type) where
  radius_p : α
  radius_p2 : α
  radius_p_inv2 : α
  radius_g : α
  radius_g_1 : α
  c : α
  flip_axis : Bool
  ellips : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.geos.KEYS {α : Type} [Num α] : (Array String) :=
  #["h", "sweep"]

@[nospecialize] def Gen.projections.geos.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "geos" then (some (Gen.projections.geos.KEYS (α := α) : (Array String))) else none

end ProjModel
