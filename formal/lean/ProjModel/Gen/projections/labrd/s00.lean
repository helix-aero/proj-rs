-- Written by formal/extract from src/projections/labrd.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.labrd.Labrd (α : Type) where
  k_rg : α
  p0s : α
  big_a : α
  c_shift : α
  ca : α
  cb : α
  cc : α
  cd : α
  e : α
  k0 : α
  phi0 : α
  one_es : α
deriving Inhabited

@[nospecialize] def Gen.projections.labrd.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.labrd.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "labrd" then (some #["azi"]) else none

end ProjModel
