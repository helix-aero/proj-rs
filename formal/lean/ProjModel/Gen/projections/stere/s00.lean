-- Written by formal/extract from src/projections/stere.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.stere.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Gen.projections.stere.Mode where
  | South
  | North
  | Oblique
  | Equator
deriving Inhabited, Repr, DecidableEq
def Gen.projections.stere.Mode.toIdx : Gen.projections.stere.Mode → Int
  | .South => 0
  | .North => 1
  | .Oblique => 2
  | .Equator => 3

structure Gen.projections.stere.Origin (α : Type) where
  phi0 : α
  k0 : α
  phits : α
  shift : α
  false_x : α
  false_y : α
deriving Inhabited

structure Gen.projections.stere.Stere (α : Type) where
  mode : Gen.projections.stere.Mode
  sin_x1 : α
  cos_x1 : α
  akm1 : α
  sinph0 : α
  cosph0 : α
  phi0 : α
  e : α
  ellips : Bool
  shift : α
  over : Bool
  false_x : α
  false_y : α
deriving Inhabited

def Gen.projections.stere.ssfn {α : Type} [Num α] (phit : α) (sinphi : α) (e : α) : α := Id.run do
  let mut sinphi := sinphi
  sinphi := sinphi * e
  return (Num.tan ((0.5 : α) * ((Rs.fracPi2 : α) + phit))) * (Num.powf (((1.0 : α) - sinphi) / ((1.0 : α) + sinphi)) ((0.5 : α) * e))

def Gen.projections.stere.TOL {α : Type} [Num α] : α :=
  (1.0e-8 : α)

def Gen.projections.stere.Stere.relative {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) (lam : α) : α :=
  (let lam'1 := lam - self.shift; if self.over = true then lam'1 else ((Gen.angle.adjlon (α := α)) lam'1))

def Gen.projections.stere.CONV {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.stere.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "stere" => some #["lat_ts"] | "ups" => some #["south"] | _ => none

end ProjModel
