-- Written by formal/extract from src/projections/ocea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.ocea.Ocea (α : Type) where
  rok : α
  rtk : α
  sinphi : α
  cosphi : α
  shift : α
  over : Bool
deriving Inhabited

def Gen.projections.ocea.Ocea.relative {α : Type} [Num α] (self : (Gen.projections.ocea.Ocea α)) (lam : α) : α :=
  (let lam'1 := lam - self.shift; if self.over = true then lam'1 else ((Gen.angle.adjlon (α := α)) lam'1))

def Gen.projections.ocea.KEYS {α : Type} [Num α] : (Array String) :=
  #["alpha", "lonc", "lat_1", "lat_2", "lon_1", "lon_2"]

def Gen.projections.ocea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "ocea" then (some (Gen.projections.ocea.KEYS (α := α) : (Array String))) else none

end ProjModel
