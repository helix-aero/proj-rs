-- Written by formal/extract from src/projections/aeqd.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.geodesic
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.aeqd.KEYS {α : Type} [Num α] : (Array String) :=
  #["guam"]

def Gen.projections.aeqd.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "aeqd" then (some (Gen.projections.aeqd.KEYS (α := α) : (Array String))) else none

inductive Gen.projections.aeqd.Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Gen.projections.aeqd.Mode.toIdx : Gen.projections.aeqd.Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Gen.projections.aeqd.Aeqd (α : Type) where
  mode : Gen.projections.aeqd.Mode
  sinph0 : α
  cosph0 : α
  phi0 : α
  es : α
  e : α
  mp : α
  m1 : α
  meridian : (Option (Gen.projmath.Meridian α))
  geodesic : (Option (Gen.geodesic.Geodesic α))
  guam : Bool
deriving Inhabited

def Gen.projections.aeqd.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.aeqd.TOL {α : Type} [Num α] : α :=
  (1.0e-14 : α)

def Gen.projections.aeqd.Aeqd.forward_sphere {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  if (match self.mode with | Gen.projections.aeqd.Mode.Equator | Gen.projections.aeqd.Mode.Oblique => true | _ => false) = true then
    let cosphi := Num.cos phi
    let sinphi := Num.sin phi
    let coslam := Num.cos lam
    let sinlam := Num.sin lam
    let cosphi_coslam := cosphi * coslam
    let cosc := (self.sinph0 * sinphi) + (self.cosph0 * cosphi_coslam)
    let t := (self.cosph0 * sinphi) - (self.sinph0 * cosphi_coslam)
    let sinc := Num.hypot (cosphi * sinlam) t
    if cosc < ((Gen.projections.aeqd.TOL (α := α) : α) - (1.0 : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    let k := if Num.eq sinc (0.0 : α) then (1.0 : α) else ((Num.atan2 sinc cosc) / sinc)
    return ((k * cosphi) * sinlam, k * t)
  let mut coslam := Num.cos lam
  let sinlam := Num.sin lam
  if self.mode = Gen.projections.aeqd.Mode.North then
    phi := -phi
    coslam := -coslam
  if (Num.abs (phi - (Rs.fracPi2 : α))) < (Gen.projections.aeqd.EPS10 (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let y := (Rs.fracPi2 : α) + phi
  return (y * sinlam, y * coslam)

def Gen.projections.aeqd.asin_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) v)

def Gen.projections.aeqd.Aeqd.inverse_sphere {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut distance := Num.hypot x y
  if distance > (Num.pi : α) then
    if (distance - (Gen.projections.aeqd.EPS10 (α := α) : α)) > (Num.pi : α) then
      throw Gen.engine.TransformError.OutsideDomain
    distance := (Num.pi : α)
  else
    if distance < (Gen.projections.aeqd.EPS10 (α := α) : α) then
      return ((0.0 : α), self.phi0)
  if (match self.mode with | Gen.projections.aeqd.Mode.Oblique | Gen.projections.aeqd.Mode.Equator => true | _ => false) = true then
    let sinc := Num.sin distance
    let cosc := Num.cos distance
    let mut t'1 : (α × α × α) := default
    if self.mode = Gen.projections.aeqd.Mode.Equator then
      let t'2 ← (Gen.projections.aeqd.asin_or (α := α)) ((y * sinc) / distance)
      let phi := t'2
      t'1 := (phi, x * sinc, cosc * distance)
    else
      let t'3 ← (Gen.projections.aeqd.asin_or (α := α)) ((cosc * self.sinph0) + (((y * sinc) * self.cosph0) / distance))
      let phi := t'3
      let y_at := (cosc - (self.sinph0 * (Num.sin phi))) * distance
      t'1 := (phi, (x * sinc) * self.cosph0, y_at)
    let (phi, x_at, y_at) := t'1
    let lam := if Num.eq y_at (0.0 : α) then (0.0 : α) else (Num.atan2 x_at y_at)
    return (lam, phi)
  if self.mode = Gen.projections.aeqd.Mode.North then
    return (Num.atan2 x (-y), (Rs.fracPi2 : α) - distance)
  else
    return (Num.atan2 x y, distance - (Rs.fracPi2 : α))

end ProjModel
