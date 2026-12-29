-- Written by formal/extract from src/projections/aeqd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.geodesic.s00
import ProjModel.Gen.projections.aeqd.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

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

@[nospecialize] def Gen.projections.aeqd.Aeqd.forward_geodesic {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) (earth : (Gen.geodesic.Geodesic α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ((Num.abs lam) < (Gen.projections.aeqd.EPS10 (α := α) : α)) ∧ ((Num.abs (phi - self.phi0)) < (Gen.projections.aeqd.EPS10 (α := α) : α)) then
    return ((0.0 : α), (0.0 : α))
  let (distance, azimuth) := Gen.geodesic.Geodesic.inverse (α := α) earth ((Gen.geodesic.degrees (α := α)) self.phi0) (0.0 : α) ((Gen.geodesic.degrees (α := α)) phi) ((Gen.geodesic.degrees (α := α)) lam)
  let azimuth'1 := (Gen.geodesic.radians (α := α)) azimuth
  return (distance * (Num.sin azimuth'1), distance * (Num.cos azimuth'1))

@[nospecialize] def Gen.projections.aeqd.Aeqd.forward_sphere {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

@[nospecialize] def Gen.projections.aeqd.Aeqd.forward {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  match self.geodesic with
  | some earth =>
    return (← Gen.projections.aeqd.Aeqd.forward_geodesic (α := α) self earth lam phi)
  | _ =>
    pure ()
  if self.guam = true then
    let meridian : (Gen.projmath.Meridian α) := self.meridian.getD default
    let cosphi := Num.cos phi
    let sinphi := Num.sin phi
    let t := (1.0 : α) / (Num.sqrt ((1.0 : α) - ((self.es * sinphi) * sinphi)))
    let x := (lam * cosphi) * t
    let y := ((Gen.projmath.Meridian.forward (α := α) meridian phi) - self.m1) + ((((((0.5 : α) * lam) * lam) * cosphi) * sinphi) * t)
    return (x, y)
  if self.meridian.isNone = true then
    return (← Gen.projections.aeqd.Aeqd.forward_sphere (α := α) self lam phi)
  let meridian : (Gen.projmath.Meridian α) := self.meridian.getD default
  let mut coslam := Num.cos lam
  if self.mode = Gen.projections.aeqd.Mode.North then
    coslam := -coslam
  let rho := Num.abs (self.mp - (Gen.projmath.Meridian.forward (α := α) meridian phi))
  return (rho * (Num.sin lam), rho * coslam)

@[nospecialize] def Gen.projections.aeqd.Aeqd.inverse_geodesic {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) (earth : (Gen.geodesic.Geodesic α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let distance := Num.hypot x y
  if distance < (Gen.projections.aeqd.EPS10 (α := α) : α) then
    return ((0.0 : α), self.phi0)
  let azimuth := (Gen.geodesic.degrees (α := α)) (Num.atan2 x y)
  let (lat, lon) := Gen.geodesic.Geodesic.direct (α := α) earth ((Gen.geodesic.degrees (α := α)) self.phi0) (0.0 : α) azimuth distance
  return ((Gen.geodesic.radians (α := α)) lon, (Gen.geodesic.radians (α := α)) lat)

@[nospecialize] def Gen.projections.aeqd.asin_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) v)

@[nospecialize] def Gen.projections.aeqd.Aeqd.inverse_sphere {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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
    let lam := if (Num.eq x_at (0.0 : α)) ∧ (Num.eq y_at (0.0 : α)) then (0.0 : α) else (Num.atan2 x_at y_at)
    return (lam, phi)
  if self.mode = Gen.projections.aeqd.Mode.North then
    return (Num.atan2 x (-y), (Rs.fracPi2 : α) - distance)
  else
    return (Num.atan2 x y, distance - (Rs.fracPi2 : α))

@[nospecialize] def Gen.projections.aeqd.Aeqd.inverse {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  match self.geodesic with
  | some earth =>
    return (← Gen.projections.aeqd.Aeqd.inverse_geodesic (α := α) self earth x y)
  | _ =>
    pure ()
  if self.guam = true then
    let meridian : (Gen.projmath.Meridian α) := self.meridian.getD default
    let x2 := ((0.5 : α) * x) * x
    let mut phi := self.phi0
    let mut t := (0.0 : α)
    for _ in Rs.rangeI (0 : Int) (3 : Int) do
      t := self.e * (Num.sin phi)
      t := Num.sqrt ((1.0 : α) - (t * t))
      phi := Gen.projmath.Meridian.inverse (α := α) meridian ((self.m1 + y) - ((x2 * (Num.tan phi)) * t))
    return ((x * t) / (Num.cos phi), phi)
  if self.meridian.isNone = true then
    return (← Gen.projections.aeqd.Aeqd.inverse_sphere (α := α) self x y)
  let meridian : (Gen.projmath.Meridian α) := self.meridian.getD default
  let distance := Num.hypot x y
  if distance < (Gen.projections.aeqd.EPS10 (α := α) : α) then
    return ((0.0 : α), self.phi0)
  let along := if self.mode = Gen.projections.aeqd.Mode.North then (self.mp - distance) else (self.mp + distance)
  let phi := Gen.projmath.Meridian.inverse (α := α) meridian along
  let lam := Num.atan2 x (if self.mode = Gen.projections.aeqd.Mode.North then (-y) else y)
  return (lam, phi)

@[nospecialize] def Gen.projections.aeqd.Aeqd.toKernel {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.aeqd.Aeqd.forward (α := α) self, inverse := Gen.projections.aeqd.Aeqd.inverse (α := α) self }
  base

end ProjModel
