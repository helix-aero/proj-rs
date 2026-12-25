-- Written by formal/extract from src/projections/laea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.laea.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.laea.Laea.forward_ellipsoid {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let coslam := Num.cos lam
  let sinlam := Num.sin lam
  let xi := Gen.projections.laea.Laea.beta (α := α) self phi
  let mut q := (Num.sin xi) * self.qp
  let (sinb, cosb) := if (match self.mode with | Gen.projections.laea.Mode.Oblique | Gen.projections.laea.Mode.Equator => true | _ => false) = true then (Num.sin xi, Num.cos xi) else ((0.0 : α), (0.0 : α))
  let mut t'1 : α := default
  match self.mode with
  | Gen.projections.laea.Mode.Oblique =>
    t'1 := ((1.0 : α) + (self.sinb1 * sinb)) + ((self.cosb1 * cosb) * coslam)
  | Gen.projections.laea.Mode.Equator =>
    t'1 := (1.0 : α) + (cosb * coslam)
  | Gen.projections.laea.Mode.North =>
    q := self.qp - q
    t'1 := (Rs.fracPi2 : α) + phi
  | Gen.projections.laea.Mode.South =>
    q := self.qp + q
    t'1 := phi - (Rs.fracPi2 : α)
  let mut b := t'1
  if (Num.abs b) < (Gen.projections.laea.EPS10 (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  match self.mode with
  | Gen.projections.laea.Mode.Oblique =>
    b := Num.sqrt ((2.0 : α) / b)
    let y := (self.ymf * b) * ((self.cosb1 * sinb) - ((self.sinb1 * cosb) * coslam))
    return (((self.xmf * b) * cosb) * sinlam, y)
  | Gen.projections.laea.Mode.Equator =>
    b := Num.sqrt ((2.0 : α) / ((1.0 : α) + (cosb * coslam)))
    return (((self.xmf * b) * cosb) * sinlam, (b * sinb) * self.ymf)
  | Gen.projections.laea.Mode.North | Gen.projections.laea.Mode.South =>
    if q ≥ (1.0e-15 : α) then
      b := Num.sqrt q
      let y := coslam * (if self.mode = Gen.projections.laea.Mode.South then b else (-b))
      return (b * sinlam, y)
    else
      return ((0.0 : α), (0.0 : α))

@[nospecialize] def Gen.projections.laea.Laea.forward_sphere {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let mut coslam := Num.cos lam
  match self.mode with
  | Gen.projections.laea.Mode.Equator | Gen.projections.laea.Mode.Oblique =>
    let y := if self.mode = Gen.projections.laea.Mode.Equator then ((1.0 : α) + (cosphi * coslam)) else (((1.0 : α) + (self.sinb1 * sinphi)) + ((self.cosb1 * cosphi) * coslam))
    if y ≤ (Gen.projections.laea.EPS10 (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let y'2 := Num.sqrt ((2.0 : α) / y)
    let x := (y'2 * cosphi) * (Num.sin lam)
    let y'3 := y'2 * (if self.mode = Gen.projections.laea.Mode.Equator then sinphi else ((self.cosb1 * sinphi) - ((self.sinb1 * cosphi) * coslam)))
    return (x, y'3)
  | Gen.projections.laea.Mode.North | Gen.projections.laea.Mode.South =>
    if self.mode = Gen.projections.laea.Mode.North then
      coslam := -coslam
    if (Num.abs (phi + self.phi0)) < (Gen.projections.laea.EPS10 (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let reduced := (Rs.fracPi4 : α) - (phi * (0.5 : α))
    let y := (2.0 : α) * (if self.mode = Gen.projections.laea.Mode.South then (Num.cos reduced) else (Num.sin reduced))
    return (y * (Num.sin lam), y * coslam)

@[nospecialize] def Gen.projections.laea.Laea.forward {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  if self.ellips = true then (Gen.projections.laea.Laea.forward_ellipsoid (α := α) self lam phi) else (Gen.projections.laea.Laea.forward_sphere (α := α) self lam phi)

@[nospecialize] def Gen.projections.laea.Laea.inverse_ellipsoid {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  let mut t'1 : α := default
  match self.mode with
  | Gen.projections.laea.Mode.Equator | Gen.projections.laea.Mode.Oblique =>
    x := x / self.dd
    y := y * self.dd
    let rho := Num.hypot x y
    if rho < (Gen.projections.laea.EPS10 (α := α) : α) then
      return ((0.0 : α), self.phi0)
    let argument := ((0.5 : α) * rho) / self.rq
    if argument > (1.0 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let sce := (2.0 : α) * (Num.asin argument)
    let cce := Num.cos sce
    let sce'3 := Num.sin sce
    x := x * sce'3
    if self.mode = Gen.projections.laea.Mode.Oblique then
      let ab := (cce * self.sinb1) + (((y * sce'3) * self.cosb1) / rho)
      y := ((rho * self.cosb1) * cce) - ((y * self.sinb1) * sce'3)
      t'1 := ab
    else
      let ab := (y * sce'3) / rho
      y := rho * cce
      t'1 := ab
  | Gen.projections.laea.Mode.North | Gen.projections.laea.Mode.South =>
    if self.mode = Gen.projections.laea.Mode.North then
      y := -y
    let q := (x * x) + (y * y)
    if Num.eq q (0.0 : α) then
      return ((0.0 : α), self.phi0)
    let mut ab := (1.0 : α) - (q / self.qp)
    if self.mode = Gen.projections.laea.Mode.South then
      ab := -ab
    t'1 := ab
  let ab := t'1
  if (Num.abs ab) > ((1.0 : α) + (Gen.projections.laea.EPS10 (α := α) : α)) then
    throw Gen.engine.TransformError.OutsideDomain
  let beta := if (Num.abs ab) ≥ (1.0 : α) then (if ab > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))) else (Num.asin ab)
  let phi := (Gen.projmath.authalic_inverse (α := α)) beta self.n self.e self.es self.one_es self.qp
  return (Num.atan2 x y, phi)

@[nospecialize] def Gen.projections.laea.Laea.inverse_sphere {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  let rh := Num.hypot x y
  if (rh * (0.5 : α)) > (1.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let mut phi := (2.0 : α) * (Num.asin (rh * (0.5 : α)))
  let (sinz, cosz) := if (match self.mode with | Gen.projections.laea.Mode.Oblique | Gen.projections.laea.Mode.Equator => true | _ => false) = true then (Num.sin phi, Num.cos phi) else ((0.0 : α), (0.0 : α))
  match self.mode with
  | Gen.projections.laea.Mode.Equator =>
    phi := if (Num.abs rh) ≤ (Gen.projections.laea.EPS10 (α := α) : α) then (0.0 : α) else (Num.asin ((y * sinz) / rh))
    x := x * sinz
    y := cosz * rh
  | Gen.projections.laea.Mode.Oblique =>
    phi := if (Num.abs rh) ≤ (Gen.projections.laea.EPS10 (α := α) : α) then self.phi0 else (Num.asin ((cosz * self.sinb1) + (((y * sinz) * self.cosb1) / rh)))
    x := x * (sinz * self.cosb1)
    y := (cosz - ((Num.sin phi) * self.sinb1)) * rh
  | Gen.projections.laea.Mode.North =>
    y := -y
    phi := (Rs.fracPi2 : α) - phi
  | Gen.projections.laea.Mode.South =>
    phi := phi - (Rs.fracPi2 : α)
  let lam := if (Num.eq y (0.0 : α)) ∧ ((match self.mode with | Gen.projections.laea.Mode.Equator | Gen.projections.laea.Mode.Oblique => true | _ => false) = true) then (0.0 : α) else (Num.atan2 x y)
  return (lam, phi)

@[nospecialize] def Gen.projections.laea.Laea.inverse {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  if self.ellips = true then (Gen.projections.laea.Laea.inverse_ellipsoid (α := α) self x y) else (Gen.projections.laea.Laea.inverse_sphere (α := α) self x y)

@[nospecialize] def Gen.projections.laea.Laea.toKernel {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.laea.Laea.forward (α := α) self, inverse := Gen.projections.laea.Laea.inverse (α := α) self }
  base

end ProjModel
