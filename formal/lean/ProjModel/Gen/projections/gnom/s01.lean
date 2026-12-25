-- Written by formal/extract from src/projections/gnom.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.geodesic.s00
import ProjModel.Gen.projections.gnom.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.gnom.Gnom (α : Type) where
  mode : Gen.projections.gnom.Mode
  sinph0 : α
  cosph0 : α
  phi0 : α
  geodesic : (Option (Gen.geodesic.Geodesic α))
deriving Inhabited

@[nospecialize] def Gen.projections.gnom.ellipsoid_forward {α : Type} [Num α] (earth : (Gen.geodesic.Geodesic α)) (phi0 : α) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let (azimuth, reduced, scale) := Gen.geodesic.Geodesic.inverse_scale (α := α) earth ((Gen.geodesic.degrees (α := α)) phi0) (0.0 : α) ((Gen.geodesic.degrees (α := α)) phi) ((Gen.geodesic.degrees (α := α)) lam)
  if scale ≤ (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let rho := reduced / scale
  let azimuth'1 := (Gen.geodesic.radians (α := α)) azimuth
  return (rho * (Num.sin azimuth'1), rho * (Num.cos azimuth'1))

@[nospecialize] def Gen.projections.gnom.Gnom.forward {α : Type} [Num α] (self : (Gen.projections.gnom.Gnom α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  match self.geodesic with
  | some earth =>
    return (← (Gen.projections.gnom.ellipsoid_forward (α := α)) earth self.phi0 lam phi)
  | _ =>
    pure ()
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let coslam := Num.cos lam
  let mut y := match self.mode with | Gen.projections.gnom.Mode.Equator => cosphi * coslam | Gen.projections.gnom.Mode.Oblique => (self.sinph0 * sinphi) + ((self.cosph0 * cosphi) * coslam) | Gen.projections.gnom.Mode.South => -sinphi | Gen.projections.gnom.Mode.North => sinphi
  if y ≤ (Gen.projections.gnom.EPS10 (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  y := (1.0 : α) / y
  let x := (y * cosphi) * (Num.sin lam)
  y := match self.mode with | Gen.projections.gnom.Mode.Equator => y * sinphi | Gen.projections.gnom.Mode.Oblique => y * ((self.cosph0 * sinphi) - ((self.sinph0 * cosphi) * coslam)) | Gen.projections.gnom.Mode.North => (y * cosphi) * (-coslam) | Gen.projections.gnom.Mode.South => (y * cosphi) * coslam
  return (x, y)

@[nospecialize] def Gen.projections.gnom.ellipsoid_inverse {α : Type} [Num α] (earth : (Gen.geodesic.Geodesic α)) (phi0 : α) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let eps := (0.01 : α) * (Num.sqrt (Num.epsilon : α))
  let azimuth := (Gen.geodesic.degrees (α := α)) (Num.atan2 x y)
  let mut rho := Num.hypot x y
  let mut distance := Num.atan rho
  let little := decide (rho ≤ (1.0 : α))
  if ¬ (little = true) then
    rho := (1.0 : α) / rho
  let line := (Gen.geodesic.GeodesicLine.from_azimuth (α := α)) earth ((Gen.geodesic.degrees (α := α)) phi0) (0.0 : α) azimuth
  let mut count := (10 : Int)
  let mut trip := false
  let mut lat := (0.0 : α)
  let mut lon := (0.0 : α)
  for _ in [0:Rs.loopFuel] do
    if ¬ (count > (0 : Int)) then break
    count := count - (1 : Int)
    let (lat1, lon1, u_along, reduced, scale) := Gen.geodesic.GeodesicLine.position (α := α) line distance
    lat := lat1
    lon := lon1
    if trip = true then
      break
    let step := if little = true then ((reduced - (rho * scale)) * scale) else (((rho * reduced) - scale) * reduced)
    distance := distance - step
    if ¬ ((Num.abs step) ≥ eps) then
      trip := true
  if trip = true then
    return ((Gen.geodesic.radians (α := α)) lon, (Gen.geodesic.radians (α := α)) lat)
  else
    throw Gen.engine.TransformError.OutsideDomain

@[nospecialize] def Gen.projections.gnom.Gnom.inverse {α : Type} [Num α] (self : (Gen.projections.gnom.Gnom α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  match self.geodesic with
  | some earth =>
    return (← (Gen.projections.gnom.ellipsoid_inverse (α := α)) earth self.phi0 x y)
  | _ =>
    pure ()
  let rh := Num.hypot x y
  let mut phi := Num.atan rh
  let sinz := Num.sin phi
  let cosz := Num.sqrt ((1.0 : α) - (sinz * sinz))
  if (Num.abs rh) ≤ (Gen.projections.gnom.EPS10 (α := α) : α) then
    return ((0.0 : α), self.phi0)
  match self.mode with
  | Gen.projections.gnom.Mode.Oblique =>
    let raw := (cosz * self.sinph0) + (((y * sinz) * self.cosph0) / rh)
    phi := if (Num.abs raw) ≥ (1.0 : α) then (if raw > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))) else (Num.asin raw)
    y := (cosz - (self.sinph0 * (Num.sin phi))) * rh
    x := x * (sinz * self.cosph0)
  | Gen.projections.gnom.Mode.Equator =>
    let raw := (y * sinz) / rh
    phi := if (Num.abs raw) ≥ (1.0 : α) then (if raw > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))) else (Num.asin raw)
    y := cosz * rh
    x := x * sinz
  | Gen.projections.gnom.Mode.South =>
    phi := phi - (Rs.fracPi2 : α)
  | Gen.projections.gnom.Mode.North =>
    phi := (Rs.fracPi2 : α) - phi
    y := -y
  return (Num.atan2 x y, phi)

@[nospecialize] def Gen.projections.gnom.Gnom.toKernel {α : Type} [Num α] (self : (Gen.projections.gnom.Gnom α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.gnom.Gnom.forward (α := α) self, inverse := Gen.projections.gnom.Gnom.inverse (α := α) self }
  base

end ProjModel
