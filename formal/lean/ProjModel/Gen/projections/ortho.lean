-- Written by formal/extract from src/projections/ortho.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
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

def Ortho.inverse {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ¬ (self.ellips = true) then
    return (← Gen.projections.ortho.Ortho.sphere_inverse (α := α) self x y)
  let (x, y) := Gen.projections.ortho.Ortho.rotate_inv (α := α) self x y
  match self.mode with
  | Gen.projections.ortho.Mode.North | Gen.projections.ortho.Mode.South =>
    let rh2 := (x * x) + (y * y)
    let mut t'1 : α := default
    if rh2 ≥ ((1.0 : α) - (1.0e-15 : α)) then
      if (rh2 - (1.0 : α)) > (Gen.projections.ortho.EPS10 (α := α) : α) then
        throw Gen.engine.TransformError.OutsideDomain
      t'1 := (0.0 : α)
    else
      t'1 := (Num.acos (Num.sqrt ((rh2 * self.one_es) / ((1.0 : α) - (self.es * rh2))))) * (if (match self.mode with | Gen.projections.ortho.Mode.North => true | _ => false) = true then (1.0 : α) else (-1.0 : α))
    let phi := t'1
    let sign := if (match self.mode with | Gen.projections.ortho.Mode.North => true | _ => false) = true then (-1.0 : α) else (1.0 : α)
    return (Num.atan2 x (y * sign), phi)
  | Gen.projections.ortho.Mode.Equator =>
    let b_ratio := (1.0 : α) / (Num.sqrt self.one_es)
    if ((x * x) + ((y * b_ratio) * (y * b_ratio))) > ((1.0 : α) + (1.0e-11 : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    let sinphi2 := if Num.eq y (0.0 : α) then (0.0 : α) else ((1.0 : α) / ((Num.powi (((1.0 : α) - self.es) / y) (2 : Int)) + self.es))
    if sinphi2 > ((1.0 : α) - (1.0e-11 : α)) then
      return ((0.0 : α), Num.copysign (Rs.fracPi2 : α) y)
    let phi := Num.copysign (Num.asin (Num.sqrt sinphi2)) y
    let sinlam := x * (Num.sqrt (((1.0 : α) - (self.es * sinphi2)) / ((1.0 : α) - sinphi2)))
    let lam := if ((Num.abs sinlam) - (1.0 : α)) > (-1.0e-15 : α) then (Num.copysign (Rs.fracPi2 : α) x) else (Num.asin sinlam)
    return (lam, phi)
  | Gen.projections.ortho.Mode.Oblique =>
    let yy := (y - self.y_shift) / self.y_scale
    if ((x * x) + (yy * yy)) > ((1.0 : α) + (1.0e-11 : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    let t'2 ← Gen.projections.ortho.Ortho.sphere_inverse_unrotated (α := α) self x yy
    let mut guess := t'2
    for _ in Rs.rangeI (0 : Int) (20 : Int) do
      let cosphi := Num.cos guess.2
      let sinphi := Num.sin guess.2
      let coslam := Num.cos guess.1
      let sinlam := Num.sin guess.1
      let one := (1.0 : α) - ((self.es * sinphi) * sinphi)
      let nu := (1.0 : α) / (Num.sqrt one)
      let xn := (nu * cosphi) * sinlam
      let yn := (nu * ((sinphi * self.cosph0) - ((cosphi * self.sinph0) * coslam))) + ((self.es * ((self.nu0 * self.sinph0) - (nu * sinphi))) * self.cosph0)
      let rho := (((1.0 : α) - self.es) * nu) / one
      let j11 := ((-rho) * sinphi) * sinlam
      let j12 := (nu * cosphi) * coslam
      let j21 := rho * ((cosphi * self.cosph0) + ((sinphi * self.sinph0) * coslam))
      let j22 := ((nu * self.sinph0) * cosphi) * sinlam
      let det := (j11 * j22) - (j12 * j21)
      if Num.eq det (0.0 : α) then
        throw Gen.engine.TransformError.OutsideDomain
      let dx := x - xn
      let dy := y - yn
      let dphi := ((j22 * dx) - (j12 * dy)) / det
      let dlam := (((-j21) * dx) + (j11 * dy)) / det
      guess := (guess.1, (guess.2 + dphi))
      if guess.2 > (Rs.fracPi2 : α) then
        guess := (guess.1, ((Rs.fracPi2 : α) - (guess.2 - (Rs.fracPi2 : α))))
        guess := (((Gen.angle.adjlon (α := α)) (guess.1 + (Num.pi : α))), guess.2)
      else
        if guess.2 < (-(Rs.fracPi2 : α)) then
          guess := (guess.1, ((-(Rs.fracPi2 : α)) + ((-(Rs.fracPi2 : α)) - guess.2)))
          guess := (((Gen.angle.adjlon (α := α)) (guess.1 + (Num.pi : α))), guess.2)
      guess := ((guess.1 + dlam), guess.2)
      if ((Num.abs dphi) < (1.0e-12 : α)) ∧ ((Num.abs dlam) < (1.0e-12 : α)) then
        return guess
    throw Gen.engine.TransformError.OutsideDomain

def Ortho.rotate_fwd {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (α × α) :=
  (((x * self.cosalpha) - (y * self.sinalpha)) * self.k0, ((x * self.sinalpha) + (y * self.cosalpha)) * self.k0)

end Gen.projections.ortho

end ProjModel
