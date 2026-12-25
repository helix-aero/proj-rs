-- Written by formal/extract from src/projections/ortho.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ortho.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Gen.projections.ortho.Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Gen.projections.ortho.Mode.toIdx : Gen.projections.ortho.Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Gen.projections.ortho.Ortho (α : Type) where
  mode : Gen.projections.ortho.Mode
  sinph0 : α
  cosph0 : α
  phi0 : α
  k0 : α
  sinalpha : α
  cosalpha : α
  es : α
  one_es : α
  nu0 : α
  y_shift : α
  y_scale : α
  ellips : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.ortho.Ortho.rotate_fwd {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (α × α) :=
  (((x * self.cosalpha) - (y * self.sinalpha)) * self.k0, ((x * self.sinalpha) + (y * self.cosalpha)) * self.k0)

@[nospecialize] def Gen.projections.ortho.Ortho.rotate_inv {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (α × α) :=
  (((self.cosalpha * x) + (self.sinalpha * y)) / self.k0, (((-self.sinalpha) * x) + (self.cosalpha * y)) / self.k0)

@[nospecialize] def Gen.projections.ortho.clamp_asin {α : Type} [Num α] (phi : α) : α :=
  if (Num.abs phi) ≥ (1.0 : α) then (if phi < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)) else (Num.asin phi)

@[nospecialize] def Gen.projections.ortho.KEYS {α : Type} [Num α] : (Array String) :=
  #["alpha"]

end ProjModel
