-- Written by formal/extract from src/projections/tpeqd.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.tpeqd.Tpeqd (α : Type) where
  cp1 : α
  sp1 : α
  cp2 : α
  sp2 : α
  ccs : α
  cs : α
  sc : α
  r2z0 : α
  z02 : α
  dlam2 : α
  hz0 : α
  thz0 : α
  rhshz0 : α
  ca : α
  sa : α
  lp : α
  lamc : α
deriving Inhabited

@[nospecialize] def Gen.projections.tpeqd.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lon_1", "lat_2", "lon_2"]

@[nospecialize] def Gen.projections.tpeqd.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "tpeqd" then (some (Gen.projections.tpeqd.KEYS (α := α) : (Array String))) else none

end ProjModel
