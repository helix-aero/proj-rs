-- Written by formal/extract from src/projections/tpeqd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle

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
  shift : α
  over : Bool
deriving Inhabited

def Gen.projections.tpeqd.Tpeqd.relative {α : Type} [Num α] (self : (Gen.projections.tpeqd.Tpeqd α)) (lam : α) : α :=
  (let lam'1 := lam - self.shift; if self.over = true then lam'1 else ((Gen.angle.adjlon (α := α)) lam'1))

def Gen.projections.tpeqd.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lon_1", "lat_2", "lon_2"]

def Gen.projections.tpeqd.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "tpeqd" then (some (Gen.projections.tpeqd.KEYS (α := α) : (Array String))) else none

end ProjModel
