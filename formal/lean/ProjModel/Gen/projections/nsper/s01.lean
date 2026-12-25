-- Written by formal/extract from src/projections/nsper.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.nsper.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.nsper.NsPer.forward {α : Type} [Num α] (self : (Gen.projections.nsper.NsPer α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let mut coslam := Num.cos lam
  let mut y := match self.mode with | Gen.projections.nsper.Mode.Oblique => (self.sinph0 * sinphi) + ((self.cosph0 * cosphi) * coslam) | Gen.projections.nsper.Mode.Equator => cosphi * coslam | Gen.projections.nsper.Mode.South => -sinphi | Gen.projections.nsper.Mode.North => sinphi
  if y < self.rp then
    throw Gen.engine.TransformError.OutsideDomain
  y := self.pn1 / (self.p - y)
  let mut x := (y * cosphi) * (Num.sin lam)
  let mut t'1 : α := default
  match self.mode with
  | Gen.projections.nsper.Mode.Oblique =>
    t'1 := y * ((self.cosph0 * sinphi) - ((self.sinph0 * cosphi) * coslam))
  | Gen.projections.nsper.Mode.Equator =>
    t'1 := y * sinphi
  | Gen.projections.nsper.Mode.North =>
    coslam := -coslam
    t'1 := (y * cosphi) * coslam
  | Gen.projections.nsper.Mode.South =>
    t'1 := (y * cosphi) * coslam
  y := t'1
  if self.tilt = true then
    let yt := (y * self.cg) + (x * self.sg)
    let ba := (1.0 : α) / (((yt * self.sw) * self.h) + self.cw)
    x := (((x * self.cg) - (y * self.sg)) * self.cw) * ba
    y := yt * ba
  return (x, y)

@[nospecialize] def Gen.projections.nsper.NsPer.inverse {α : Type} [Num α] (self : (Gen.projections.nsper.NsPer α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  if self.tilt = true then
    let yt := (1.0 : α) / (self.pn1 - (y * self.sw))
    let bm := (self.pn1 * x) * yt
    let bq := ((self.pn1 * y) * self.cw) * yt
    x := (bm * self.cg) + (bq * self.sg)
    y := (bq * self.cg) - (bm * self.sg)
  let rh := Num.hypot x y
  if (Num.abs rh) ≤ (Gen.projections.nsper.EPS10 (α := α) : α) then
    return ((0.0 : α), self.phi0)
  let sinz := (1.0 : α) - ((rh * rh) * self.pfact)
  if sinz < (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let sinz'1 := (self.p - (Num.sqrt sinz)) / ((self.pn1 / rh) + (rh / self.pn1))
  let cosz := Num.sqrt ((1.0 : α) - (sinz'1 * sinz'1))
  let mut t'2 : α := default
  match self.mode with
  | Gen.projections.nsper.Mode.Oblique =>
    let phi := Num.asin ((cosz * self.sinph0) + (((y * sinz'1) * self.cosph0) / rh))
    y := (cosz - (self.sinph0 * (Num.sin phi))) * rh
    x := x * (sinz'1 * self.cosph0)
    t'2 := phi
  | Gen.projections.nsper.Mode.Equator =>
    let phi := Num.asin ((y * sinz'1) / rh)
    y := cosz * rh
    x := x * sinz'1
    t'2 := phi
  | Gen.projections.nsper.Mode.North =>
    y := -y
    t'2 := Num.asin cosz
  | Gen.projections.nsper.Mode.South =>
    t'2 := -(Num.asin cosz)
  let phi := t'2
  return (Num.atan2 x y, phi)

@[nospecialize] def Gen.projections.nsper.NsPer.toKernel {α : Type} [Num α] (self : (Gen.projections.nsper.NsPer α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.nsper.NsPer.forward (α := α) self, inverse := Gen.projections.nsper.NsPer.inverse (α := α) self }
  base

end ProjModel
