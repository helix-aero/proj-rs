-- Written by formal/extract from src/projections/ortho.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.ortho.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ortho.Ortho.sphere_forward {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let cosphi := Num.cos phi
  let coslam := Num.cos lam
  let sinphi := Num.sin phi
  let mut t'1 : α := default
  match self.mode with
  | Gen.projections.ortho.Mode.Equator =>
    if (cosphi * coslam) < (-(Gen.projections.ortho.EPS10 (α := α) : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    t'1 := sinphi
  | Gen.projections.ortho.Mode.Oblique =>
    if ((self.sinph0 * sinphi) + ((self.cosph0 * cosphi) * coslam)) < (-(Gen.projections.ortho.EPS10 (α := α) : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    t'1 := (self.cosph0 * sinphi) - ((self.sinph0 * cosphi) * coslam)
  | Gen.projections.ortho.Mode.North =>
    if ((Num.abs (phi - self.phi0)) - (Gen.projections.ortho.EPS10 (α := α) : α)) > (Rs.fracPi2 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    t'1 := cosphi * (-coslam)
  | Gen.projections.ortho.Mode.South =>
    if ((Num.abs (phi - self.phi0)) - (Gen.projections.ortho.EPS10 (α := α) : α)) > (Rs.fracPi2 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    t'1 := cosphi * coslam
  let y := t'1
  return Gen.projections.ortho.Ortho.rotate_fwd (α := α) self (cosphi * (Num.sin lam)) y

@[nospecialize] def Gen.projections.ortho.Ortho.forward {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ¬ (self.ellips = true) then
    return (← Gen.projections.ortho.Ortho.sphere_forward (α := α) self lam phi)
  let cosphi := Num.cos phi
  let sinphi := Num.sin phi
  let coslam := Num.cos lam
  let sinlam := Num.sin lam
  if ((self.sinph0 * sinphi) + ((self.cosph0 * cosphi) * coslam)) < (-(Gen.projections.ortho.EPS10 (α := α) : α)) then
    throw Gen.engine.TransformError.OutsideDomain
  let nu := (1.0 : α) / (Num.sqrt ((1.0 : α) - ((self.es * sinphi) * sinphi)))
  let x := (nu * cosphi) * sinlam
  let y := (nu * ((sinphi * self.cosph0) - ((cosphi * self.sinph0) * coslam))) + ((self.es * ((self.nu0 * self.sinph0) - (nu * sinphi))) * self.cosph0)
  return Gen.projections.ortho.Ortho.rotate_fwd (α := α) self x y

@[nospecialize] def Gen.projections.ortho.Ortho.sphere_inverse_unrotated {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

@[nospecialize] def Gen.projections.ortho.Ortho.sphere_inverse {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x'1, y'2) := Gen.projections.ortho.Ortho.rotate_inv (α := α) self x y; Gen.projections.ortho.Ortho.sphere_inverse_unrotated (α := α) self x'1 y'2)

@[nospecialize] def Gen.projections.ortho.Ortho.inverse {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ¬ (self.ellips = true) then
    return (← Gen.projections.ortho.Ortho.sphere_inverse (α := α) self x y)
  let (x'1, y'2) := Gen.projections.ortho.Ortho.rotate_inv (α := α) self x y
  match self.mode with
  | Gen.projections.ortho.Mode.North | Gen.projections.ortho.Mode.South =>
    let rh2 := (x'1 * x'1) + (y'2 * y'2)
    let mut t'4 : α := default
    if rh2 ≥ ((1.0 : α) - (1.0e-15 : α)) then
      if (rh2 - (1.0 : α)) > (Gen.projections.ortho.EPS10 (α := α) : α) then
        throw Gen.engine.TransformError.OutsideDomain
      t'4 := (0.0 : α)
    else
      t'4 := (Num.acos (Num.sqrt ((rh2 * self.one_es) / ((1.0 : α) - (self.es * rh2))))) * (if (match self.mode with | Gen.projections.ortho.Mode.North => true | _ => false) = true then (1.0 : α) else (-1.0 : α))
    let phi := t'4
    let sign := if (match self.mode with | Gen.projections.ortho.Mode.North => true | _ => false) = true then (-1.0 : α) else (1.0 : α)
    return (Num.atan2 x'1 (y'2 * sign), phi)
  | Gen.projections.ortho.Mode.Equator =>
    let b_ratio := (1.0 : α) / (Num.sqrt self.one_es)
    if ((x'1 * x'1) + ((y'2 * b_ratio) * (y'2 * b_ratio))) > ((1.0 : α) + (1.0e-11 : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    let sinphi2 := if Num.eq y'2 (0.0 : α) then (0.0 : α) else ((1.0 : α) / ((Num.powi (((1.0 : α) - self.es) / y'2) (2 : Int)) + self.es))
    if sinphi2 > ((1.0 : α) - (1.0e-11 : α)) then
      return ((0.0 : α), Num.copysign (Rs.fracPi2 : α) y'2)
    let phi := Num.copysign (Num.asin (Num.sqrt sinphi2)) y'2
    let sinlam := x'1 * (Num.sqrt (((1.0 : α) - (self.es * sinphi2)) / ((1.0 : α) - sinphi2)))
    let lam := if ((Num.abs sinlam) - (1.0 : α)) > (-1.0e-15 : α) then (Num.copysign (Rs.fracPi2 : α) x'1) else (Num.asin sinlam)
    return (lam, phi)
  | Gen.projections.ortho.Mode.Oblique =>
    let yy := (y'2 - self.y_shift) / self.y_scale
    if ((x'1 * x'1) + (yy * yy)) > ((1.0 : α) + (1.0e-11 : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    let t'7 ← Gen.projections.ortho.Ortho.sphere_inverse_unrotated (α := α) self x'1 yy
    let mut guess := t'7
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
      let dx := x'1 - xn
      let dy := y'2 - yn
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

@[nospecialize] def Gen.projections.ortho.Ortho.toKernel {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ortho.Ortho.forward (α := α) self, inverse := Gen.projections.ortho.Ortho.inverse (α := α) self }
  base

end ProjModel
