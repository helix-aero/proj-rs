-- Written by formal/extract from src/projections/nzmg.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.nzmg.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.nzmg.Nzmg (α : Type) where
  frame : (Gen.engine.Frame α)
  lam0 : α
  phi0 : α
deriving Inhabited

def Gen.projections.nzmg.Nzmg.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.nzmg.Nzmg α)) : (α × α) :=
  ((Gen.projections.nzmg.AXIS (α := α) : α), Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Gen.projections.nzmg.geographic {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lon : α) (lat : α) (lam0 : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lon := lon
  let mut lat := lat
  if (¬ ((Num.isFinite lon) = true)) ∨ (¬ ((Num.isFinite lat) = true)) then
    throw Gen.engine.TransformError.NonFinite
  if (Num.abs lat) > (Rs.fracPi2 : α) then
    if lat > (0.0 : α) then
      if (lat - (Rs.fracPi2 : α)) > (Gen.projections.nzmg.EPS_LAT (α := α) : α) then
        throw Gen.engine.TransformError.InvalidCoord
      lat := (Rs.fracPi2 : α)
    else
      if (lat - (Rs.fracPi2 : α)) < (-(Gen.projections.nzmg.EPS_LAT (α := α) : α)) then
        throw Gen.engine.TransformError.InvalidCoord
      else
        lat := -(Rs.fracPi2 : α)
  if ((Num.abs lon) > (Num.pi : α)) ∧ ((Num.abs lon) > (10.0 : α)) then
    throw Gen.engine.TransformError.InvalidCoord
  if frame.geoc = true then
    let limit := (Rs.fracPi2 : α) - (1.0e-9 : α)
    if ((Num.abs lat) ≤ limit) ∧ (¬ Num.eq (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth) (1.0 : α)) then
      lat := Num.atan ((Num.tan lat) / (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth))
  lon := (lon - frame.from_greenwich) - lam0
  if ¬ (frame.over = true) then
    lon := (Gen.angle.adjlon (α := α)) lon
  return (lon, lat)

def Gen.projections.nzmg.Nzmg.forward {α : Type} [Num α] (self : (Gen.projections.nzmg.Nzmg α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← (Gen.projections.nzmg.geographic (α := α)) self.frame coord.x coord.y self.lam0
  let (lam, phi) := t'1
  let scaled := (phi - self.phi0) * (Gen.projections.nzmg.RAD_TO_SEC5 (α := α) : α)
  let point := (Gen.projections.nzmg.zpoly1 (α := α)) ({ re := (Gen.projections.nzmg.horner (α := α)) scaled (Gen.projections.nzmg.TPSI (α := α) : (Array α)), im := lam } : (Gen.projections.nzmg.Complex α)) (Gen.projections.nzmg.BF (α := α) : (Array (Gen.projections.nzmg.Complex α)))
  return ({ x := self.frame.fr_meter * (((Gen.projections.nzmg.AXIS (α := α) : α) * point.im) + (Gen.projections.nzmg.FALSE_EASTING (α := α) : α)), y := self.frame.fr_meter * (((Gen.projections.nzmg.AXIS (α := α) : α) * point.re) + (Gen.projections.nzmg.FALSE_NORTHING (α := α) : α)), z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.nzmg.Nzmg.input_kind {α : Type} [Num α] (self : (Gen.projections.nzmg.Nzmg α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.nzmg.Nzmg.inverse {α : Type} [Num α] (self : (Gen.projections.nzmg.Nzmg α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let x := ((self.frame.to_meter * coord.x) - (Gen.projections.nzmg.FALSE_EASTING (α := α) : α)) / (Gen.projections.nzmg.AXIS (α := α) : α)
  let y := ((self.frame.to_meter * coord.y) - (Gen.projections.nzmg.FALSE_NORTHING (α := α) : α)) / (Gen.projections.nzmg.AXIS (α := α) : α)
  let mut point := ({ re := y, im := x } : (Gen.projections.nzmg.Complex α))
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let (value, derivative) := (Gen.projections.nzmg.zpolyd1 (α := α)) point (Gen.projections.nzmg.BF (α := α) : (Array (Gen.projections.nzmg.Complex α)))
    let mut value := value
    value := ({ value with re := value.re - y } : (Gen.projections.nzmg.Complex α))
    value := ({ value with im := value.im - x } : (Gen.projections.nzmg.Complex α))
    let den := (derivative.re * derivative.re) + (derivative.im * derivative.im)
    if Num.eq den (0.0 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let d_re := (-((value.re * derivative.re) + (value.im * derivative.im))) / den
    let d_im := (-((value.im * derivative.re) - (value.re * derivative.im))) / den
    point := ({ point with re := point.re + d_re } : (Gen.projections.nzmg.Complex α))
    point := ({ point with im := point.im + d_im } : (Gen.projections.nzmg.Complex α))
    if ((Num.abs d_re) + (Num.abs d_im)) ≤ (Gen.projections.nzmg.EPSLN (α := α) : α) then
      converged := true
      break
  if ¬ (converged = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let mut lam := (point.im + self.frame.from_greenwich) + self.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  let phi := self.phi0 + (((Gen.projections.nzmg.horner (α := α)) point.re (Gen.projections.nzmg.TPHI (α := α) : (Array α))) * (Gen.projections.nzmg.SEC5_TO_RAD (α := α) : α))
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.nzmg.Nzmg.output_kind {α : Type} [Num α] (self : (Gen.projections.nzmg.Nzmg α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

end ProjModel
