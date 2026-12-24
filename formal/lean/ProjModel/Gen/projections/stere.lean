-- Written by formal/extract from src/projections/stere.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.stere.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "stere" => some #["lat_ts"] | "ups" => some #["south"] | _ => none

def Gen.projections.stere.CONV {α : Type} [Num α] : α :=
  (1.0e-10 : α)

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

def Gen.projections.stere.Stere.forward_ellipsoid {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  let mut coslam := Num.cos lam
  let sinlam := Num.sin lam
  let mut sinphi := Num.sin phi
  let (sin_x, cos_x) := if (match self.mode with | Gen.projections.stere.Mode.Oblique | Gen.projections.stere.Mode.Equator => true | _ => false) = true then (let x := ((2.0 : α) * (Num.atan ((Gen.projections.stere.ssfn (α := α)) phi sinphi self.e))) - (Rs.fracPi2 : α); (Num.sin x, Num.cos x)) else ((0.0 : α), (0.0 : α))
  let mut t'1 : (α × α) := default
  match self.mode with
  | Gen.projections.stere.Mode.Oblique =>
    let denom := self.cos_x1 * (((1.0 : α) + (self.sin_x1 * sin_x)) + ((self.cos_x1 * cos_x) * coslam))
    if Num.eq denom (0.0 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let scale := self.akm1 / denom
    t'1 := (scale * cos_x, scale * ((self.cos_x1 * sin_x) - ((self.sin_x1 * cos_x) * coslam)))
  | Gen.projections.stere.Mode.Equator =>
    let (scale, y) := if Num.eq ((1.0 : α) + (cos_x * coslam)) (0.0 : α) then ((0.0 : α), (Num.infinity : α)) else (let scale := self.akm1 / ((1.0 : α) + (cos_x * coslam)); (scale, scale * sin_x))
    t'1 := (scale * cos_x, y)
  | Gen.projections.stere.Mode.South | Gen.projections.stere.Mode.North =>
    if self.mode = Gen.projections.stere.Mode.South then
      phi := -phi
      coslam := -coslam
      sinphi := -sinphi
    let radial := if (Num.abs (phi - (Rs.fracPi2 : α))) < (1.0e-15 : α) then (0.0 : α) else (self.akm1 * ((Gen.projmath.tsfn (α := α)) phi sinphi self.e))
    t'1 := (radial, (-radial) * coslam)
  let (x, y) := t'1
  return (x * sinlam, y)

def Gen.projections.stere.TOL {α : Type} [Num α] : α :=
  (1.0e-8 : α)

def Gen.projections.stere.Stere.forward_sphere {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let mut coslam := Num.cos lam
  let sinlam := Num.sin lam
  match self.mode with
  | Gen.projections.stere.Mode.Equator | Gen.projections.stere.Mode.Oblique =>
    let y := if self.mode = Gen.projections.stere.Mode.Equator then ((1.0 : α) + (cosphi * coslam)) else (((1.0 : α) + (self.sinph0 * sinphi)) + ((self.cosph0 * cosphi) * coslam))
    if y ≤ (Gen.projections.stere.EPS10 (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let y'2 := self.akm1 / y
    let scaled := if self.mode = Gen.projections.stere.Mode.Equator then sinphi else ((self.cosph0 * sinphi) - ((self.sinph0 * cosphi) * coslam))
    return ((y'2 * cosphi) * sinlam, y'2 * scaled)
  | Gen.projections.stere.Mode.North | Gen.projections.stere.Mode.South =>
    if self.mode = Gen.projections.stere.Mode.North then
      coslam := -coslam
      phi := -phi
    if (Num.abs (phi - (Rs.fracPi2 : α))) < (Gen.projections.stere.TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let y := self.akm1 * (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi)))
    return (sinlam * y, y * coslam)

def Gen.projections.stere.Stere.relative {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) (lam : α) : α :=
  (let lam'1 := lam - self.shift; if self.over = true then lam'1 else ((Gen.angle.adjlon (α := α)) lam'1))

def Gen.projections.stere.Stere.forward {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lam'1 := Gen.projections.stere.Stere.relative (α := α) self lam
  let mut t'2 : (α × α) := default
  if self.ellips = true then
    let t'3 ← Gen.projections.stere.Stere.forward_ellipsoid (α := α) self lam'1 phi
    t'2 := t'3
  else
    let t'4 ← Gen.projections.stere.Stere.forward_sphere (α := α) self lam'1 phi
    t'2 := t'4
  let (x, y) := t'2
  return (x + self.false_x, y + self.false_y)

def Gen.projections.stere.Stere.inverse_ellipsoid {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  let rho := Num.hypot x y
  let mut t'1 : (α × α × α × α) := default
  match self.mode with
  | Gen.projections.stere.Mode.Oblique | Gen.projections.stere.Mode.Equator =>
    let tp := (2.0 : α) * (Num.atan2 (rho * self.cos_x1) self.akm1)
    let cosphi := Num.cos tp
    let sinphi := Num.sin tp
    let phi_l := if Num.eq rho (0.0 : α) then (Num.asin (cosphi * self.sin_x1)) else (Num.asin ((cosphi * self.sin_x1) + (((y * sinphi) * self.cos_x1) / rho)))
    let tp'3 := Num.tan ((0.5 : α) * ((Rs.fracPi2 : α) + phi_l))
    x := x * sinphi
    y := ((rho * self.cos_x1) * cosphi) - ((y * self.sin_x1) * sinphi)
    t'1 := (tp'3, phi_l, (Rs.fracPi2 : α), (0.5 : α) * self.e)
  | Gen.projections.stere.Mode.North | Gen.projections.stere.Mode.South =>
    if self.mode = Gen.projections.stere.Mode.North then
      y := -y
    let tp := (-rho) / self.akm1
    let phi_l := (Rs.fracPi2 : α) - ((2.0 : α) * (Num.atan tp))
    t'1 := (tp, phi_l, -(Rs.fracPi2 : α), (-0.5 : α) * self.e)
  let (tp, phi_l, halfpi, halfe) := t'1
  let mut phi_l := phi_l
  for _ in Rs.rangeI (0 : Int) (8 : Int) do
    let sinphi := self.e * (Num.sin phi_l)
    let phi := ((2.0 : α) * (Num.atan (tp * (Num.powf (((1.0 : α) + sinphi) / ((1.0 : α) - sinphi)) halfe)))) - halfpi
    if (Num.abs (phi_l - phi)) < (Gen.projections.stere.CONV (α := α) : α) then
      let phi'5 := if self.mode = Gen.projections.stere.Mode.South then (-phi) else phi
      let lam := if (Num.eq x (0.0 : α)) ∧ (Num.eq y (0.0 : α)) then (0.0 : α) else (Num.atan2 x y)
      return (lam, phi'5)
    phi_l := phi
  throw Gen.engine.TransformError.OutsideDomain

def Gen.projections.stere.Stere.inverse_sphere {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let rh := Num.hypot x y
  let c := (2.0 : α) * (Num.atan (rh / self.akm1))
  let sinc := Num.sin c
  let cosc := Num.cos c
  match self.mode with
  | Gen.projections.stere.Mode.Equator =>
    let phi := if (Num.abs rh) ≤ (Gen.projections.stere.EPS10 (α := α) : α) then (0.0 : α) else (Num.asin ((y * sinc) / rh))
    let lam := if (¬ Num.eq cosc (0.0 : α)) ∨ (¬ Num.eq x (0.0 : α)) then (Num.atan2 (x * sinc) (cosc * rh)) else (0.0 : α)
    return (lam, phi)
  | Gen.projections.stere.Mode.Oblique =>
    let phi := if (Num.abs rh) ≤ (Gen.projections.stere.EPS10 (α := α) : α) then self.phi0 else (Num.asin ((cosc * self.sinph0) + (((y * sinc) * self.cosph0) / rh)))
    let c'3 := cosc - (self.sinph0 * (Num.sin phi))
    let lam := if (¬ Num.eq c'3 (0.0 : α)) ∨ (¬ Num.eq x (0.0 : α)) then (Num.atan2 ((x * sinc) * self.cosph0) (c'3 * rh)) else (0.0 : α)
    return (lam, phi)
  | Gen.projections.stere.Mode.North | Gen.projections.stere.Mode.South =>
    if self.mode = Gen.projections.stere.Mode.North then
      y := -y
    let phi := if (Num.abs rh) ≤ (Gen.projections.stere.EPS10 (α := α) : α) then self.phi0 else (if self.mode = Gen.projections.stere.Mode.South then (Num.asin (-cosc)) else (Num.asin cosc))
    let lam := if (Num.eq x (0.0 : α)) ∧ (Num.eq y (0.0 : α)) then (0.0 : α) else (Num.atan2 x y)
    return (lam, phi)

def Gen.projections.stere.Stere.inverse {α : Type} [Num α] (self : (Gen.projections.stere.Stere α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x'1 := x - self.false_x
  let y'2 := y - self.false_y
  let mut t'3 : (α × α) := default
  if self.ellips = true then
    let t'4 ← Gen.projections.stere.Stere.inverse_ellipsoid (α := α) self x'1 y'2
    t'3 := t'4
  else
    let t'5 ← Gen.projections.stere.Stere.inverse_sphere (α := α) self x'1 y'2
    t'3 := t'5
  let (lam, phi) := t'3
  return (lam + self.shift, phi)

def Gen.projections.stere.origin_stere {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.projections.stere.Origin α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_ts"
  let phits := Num.abs (t'1.getD (Rs.fracPi2 : α))
  return ({ phi0 := frame.phi0, k0 := frame.k0, phits := phits, shift := (0.0 : α), false_x := (0.0 : α), false_y := (0.0 : α) } : (Gen.projections.stere.Origin α))

def Gen.projections.stere.origin_ups {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.projections.stere.Origin α)) := do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for es: only ellipsoidal formulation supported")
  let phi0 := if (Gen.engine.Params.flag (α := α) params "south") = true then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return ({ phi0 := phi0, k0 := (0.994 : α), phits := (Rs.fracPi2 : α), shift := -frame.lam0, false_x := ((2000000.0 : α) - frame.x0) / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth), false_y := ((2000000.0 : α) - frame.y0) / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) } : (Gen.projections.stere.Origin α))

def Gen.projections.stere.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.projections.stere.Origin α) := default
  match name with
  | "stere" =>
    let t'3 ← (Gen.projections.stere.origin_stere (α := α)) params frame
    t'1 := t'3
  | "ups" =>
    let t'5 ← (Gen.projections.stere.origin_ups (α := α)) params frame
    t'1 := t'5
  | _ =>
    return none
  let origin := t'1
  let t := Num.abs origin.phi0
  let mode := if (Num.abs (t - (Rs.fracPi2 : α))) < (Gen.projections.stere.EPS10 (α := α) : α) then (if origin.phi0 < (0.0 : α) then Gen.projections.stere.Mode.South else Gen.projections.stere.Mode.North) else (if t > (Gen.projections.stere.EPS10 (α := α) : α) then Gen.projections.stere.Mode.Oblique else Gen.projections.stere.Mode.Equator)
  let ellips := decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α))
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let mut t'7 : (α × α × α × α × α) := default
  if ellips = true then
    match mode with
    | Gen.projections.stere.Mode.North | Gen.projections.stere.Mode.South =>
      let mut t'9 : α := default
      if (Num.abs (origin.phits - (Rs.fracPi2 : α))) < (Gen.projections.stere.EPS10 (α := α) : α) then
        t'9 := ((2.0 : α) * origin.k0) / (Num.sqrt ((Num.powf ((1.0 : α) + e) ((1.0 : α) + e)) * (Num.powf ((1.0 : α) - e) ((1.0 : α) - e))))
      else
        let t'10 := Num.sin origin.phits
        let mut akm1 := (Num.cos origin.phits) / ((Gen.projmath.tsfn (α := α)) origin.phits t'10 e)
        let t'11 := t'10 * e
        akm1 := akm1 / (Num.sqrt ((1.0 : α) - (t'11 * t'11)))
        t'9 := akm1
      let akm1 := t'9
      t'7 := (akm1, (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α))
    | Gen.projections.stere.Mode.Equator | Gen.projections.stere.Mode.Oblique =>
      let t'13 := Num.sin origin.phi0
      let x := ((2.0 : α) * (Num.atan ((Gen.projections.stere.ssfn (α := α)) origin.phi0 t'13 e))) - (Rs.fracPi2 : α)
      let te := t'13 * e
      let akm1 := (((2.0 : α) * origin.k0) * (Num.cos origin.phi0)) / (Num.sqrt ((1.0 : α) - (te * te)))
      t'7 := (akm1, Num.sin x, Num.cos x, (0.0 : α), (0.0 : α))
  else
    match mode with
    | Gen.projections.stere.Mode.Oblique =>
      t'7 := ((2.0 : α) * origin.k0, (0.0 : α), (0.0 : α), Num.sin origin.phi0, Num.cos origin.phi0)
    | Gen.projections.stere.Mode.Equator =>
      t'7 := ((2.0 : α) * origin.k0, (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α))
    | Gen.projections.stere.Mode.South | Gen.projections.stere.Mode.North =>
      let akm1 := if (Num.abs (origin.phits - (Rs.fracPi2 : α))) ≥ (Gen.projections.stere.EPS10 (α := α) : α) then ((Num.cos origin.phits) / (Num.tan ((Rs.fracPi4 : α) - ((0.5 : α) * origin.phits)))) else ((2.0 : α) * origin.k0)
      t'7 := (akm1, (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α))
  let (akm1, sin_x1, cos_x1, sinph0, cosph0) := t'7
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.stere.Stere.forward (α := α) ({ mode := mode, sin_x1 := sin_x1, cos_x1 := cos_x1, akm1 := akm1, sinph0 := sinph0, cosph0 := cosph0, phi0 := origin.phi0, e := e, ellips := ellips, shift := origin.shift, over := frame.over, false_x := origin.false_x, false_y := origin.false_y } : (Gen.projections.stere.Stere α))) (Gen.projections.stere.Stere.inverse (α := α) ({ mode := mode, sin_x1 := sin_x1, cos_x1 := cos_x1, akm1 := akm1, sinph0 := sinph0, cosph0 := cosph0, phi0 := origin.phi0, e := e, ellips := ellips, shift := origin.shift, over := frame.over, false_x := origin.false_x, false_y := origin.false_y } : (Gen.projections.stere.Stere α))))

end ProjModel
