-- Written by formal/extract from src/projections/ortho.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.ortho

def KEYS {α : Type} [Num α] : (Array String) :=
  #["alpha"]

def EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Mode.toIdx : Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Ortho (α : Type) where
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

def Ortho.rotate_fwd {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (α × α) :=
  (((x * self.cosalpha) - (y * self.sinalpha)) * self.k0, ((x * self.sinalpha) + (y * self.cosalpha)) * self.k0)

def Ortho.rotate_inv {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (α × α) :=
  (((self.cosalpha * x) + (self.sinalpha * y)) / self.k0, (((-self.sinalpha) * x) + (self.cosalpha * y)) / self.k0)

def clamp_asin {α : Type} [Num α] (phi : α) : α :=
  if (Num.abs phi) ≥ (1.0 : α) then (if phi < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)) else (Num.asin phi)

def Ortho.sphere_inverse_unrotated {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let rh := Num.hypot x y
  let mut sinc := rh
  if sinc > (1.0 : α) then
    if (sinc - (1.0 : α)) > (Gen.projections.ortho.EPS10 (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    sinc := (1.0 : α)
  let cosc := Num.sqrt ((1.0 : α) - (sinc * sinc))
  if (Num.abs rh) ≤ (Gen.projections.ortho.EPS10 (α := α) : α) then
    return ((0.0 : α), self.phi0)
  let (phi, xx, yy) := match self.mode with | Gen.projections.ortho.Mode.North => (Num.acos sinc, x, -y) | Gen.projections.ortho.Mode.South => (-(Num.acos sinc), x, y) | Gen.projections.ortho.Mode.Equator => (let phi := (Gen.projections.ortho.clamp_asin (α := α)) ((y * sinc) / rh); (phi, x * sinc, cosc * rh)) | Gen.projections.ortho.Mode.Oblique => (let raw := (cosc * self.sinph0) + (((y * sinc) * self.cosph0) / rh); let phi := (Gen.projections.ortho.clamp_asin (α := α)) raw; let yy := (cosc - (self.sinph0 * raw)) * rh; (phi, (x * sinc) * self.cosph0, yy))
  let lam := if (Num.eq yy (0.0 : α)) ∧ ((match self.mode with | Gen.projections.ortho.Mode.Oblique | Gen.projections.ortho.Mode.Equator => true | _ => false) = true) then (if Num.eq xx (0.0 : α) then (0.0 : α) else (if xx < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α))) else (Num.atan2 xx yy)
  return (lam, phi)

def Ortho.sphere_inverse {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x, y) := Gen.projections.ortho.Ortho.rotate_inv (α := α) self x y; Gen.projections.ortho.Ortho.sphere_inverse_unrotated (α := α) self x y)

end Gen.projections.ortho

end ProjModel
