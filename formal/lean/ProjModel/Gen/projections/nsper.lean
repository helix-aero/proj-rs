-- Written by formal/extract from src/projections/nsper.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.nsper.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "nsper" => some #["h"] | "tpers" => some #["h", "tilt", "azi"] | _ => none

def Gen.projections.nsper.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Gen.projections.nsper.Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Gen.projections.nsper.Mode.toIdx : Gen.projections.nsper.Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Gen.projections.nsper.NsPer (α : Type) where
  mode : Gen.projections.nsper.Mode
  sinph0 : α
  cosph0 : α
  phi0 : α
  p : α
  rp : α
  pn1 : α
  pfact : α
  h : α
  cg : α
  sg : α
  sw : α
  cw : α
  tilt : Bool
deriving Inhabited

def Gen.projections.nsper.NsPer.forward {α : Type} [Num α] (self : (Gen.projections.nsper.NsPer α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.nsper.NsPer.inverse {α : Type} [Num α] (self : (Gen.projections.nsper.NsPer α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.nsper.finish {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (height : α) (tilt : Bool) (cg : α) (sg : α) (cw : α) (sw : α) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let pn1 := height / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)
  if (pn1 ≤ (0.0 : α)) ∨ (pn1 > (1.0e10 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for h")
  let mode := if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) < (Gen.projections.nsper.EPS10 (α := α) : α) then (if frame.phi0 < (0.0 : α) then Gen.projections.nsper.Mode.South else Gen.projections.nsper.Mode.North) else (if (Num.abs frame.phi0) < (Gen.projections.nsper.EPS10 (α := α) : α) then Gen.projections.nsper.Mode.Equator else Gen.projections.nsper.Mode.Oblique)
  let (sinph0, cosph0) := if mode = Gen.projections.nsper.Mode.Oblique then (Num.sin frame.phi0, Num.cos frame.phi0) else ((0.0 : α), (0.0 : α))
  let p := (1.0 : α) + pn1
  return Gen.engine.classic_step (α := α) frame (Gen.projections.nsper.NsPer.forward (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, phi0 := frame.phi0, p := p, rp := (1.0 : α) / p, pn1 := pn1, pfact := (p + (1.0 : α)) / pn1, h := (1.0 : α) / pn1, cg := cg, sg := sg, sw := sw, cw := cw, tilt := tilt } : (Gen.projections.nsper.NsPer α))) (Gen.projections.nsper.NsPer.inverse (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, phi0 := frame.phi0, p := p, rp := (1.0 : α) / p, pn1 := pn1, pfact := (p + (1.0 : α)) / pn1, h := (1.0 : α) / pn1, cg := cg, sg := sg, sw := sw, cw := cw, tilt := tilt } : (Gen.projections.nsper.NsPer α)))

def Gen.projections.nsper.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match name with
  | "nsper" =>
    let t'1 ← Gen.engine.Params.number (α := α) params "h"
    let height := t'1.getD (0.0 : α)
    let t'2 ← (Gen.projections.nsper.finish (α := α)) frame height false (1.0 : α) (0.0 : α) (1.0 : α) (0.0 : α)
    return some t'2
  | "tpers" =>
    let t'3 ← Gen.engine.Params.number (α := α) params "h"
    let height := t'3.getD (0.0 : α)
    let t'4 ← Gen.engine.Params.radians (α := α) params "tilt"
    let omega := t'4.getD (0.0 : α)
    let t'5 ← Gen.engine.Params.radians (α := α) params "azi"
    let gamma := t'5.getD (0.0 : α)
    let t'6 ← (Gen.projections.nsper.finish (α := α)) frame height true (Num.cos gamma) (Num.sin gamma) (Num.cos omega) (Num.sin omega)
    return some t'6
  | _ =>
    return none

end ProjModel
