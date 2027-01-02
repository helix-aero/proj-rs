-- Written by formal/extract from src/projections/laea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.laea.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Gen.projections.laea.Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Gen.projections.laea.Mode.toIdx : Gen.projections.laea.Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Gen.projections.laea.Laea (α : Type) where
  mode : Gen.projections.laea.Mode
  sinb1 : α
  cosb1 : α
  xmf : α
  ymf : α
  qp : α
  dd : α
  rq : α
  phi0 : α
  ellips : Bool
  n : α
  e : α
  es : α
  one_es : α
  fwd_coeffs : (Array α)
  inv_coeffs : (Array α)
deriving Inhabited

@[nospecialize] def Gen.projections.laea.Laea.beta {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (phi : α) : α :=
  (Gen.projmath.authalic_forward (α := α)) phi (Num.sin phi) self.n self.e self.one_es self.qp

@[nospecialize] def Gen.projections.laea.SERIES_N {α : Type} [Num α] : α :=
  (0.01 : α)

@[nospecialize] def Gen.projections.laea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "laea" then (some #[]) else none

end ProjModel
