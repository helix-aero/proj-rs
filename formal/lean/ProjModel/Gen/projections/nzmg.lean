-- Written by formal/extract from src/projections/nzmg.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.nzmg.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "nzmg" then (some #[]) else none

def Gen.projections.nzmg.AXIS {α : Type} [Num α] : α :=
  (6378388.0 : α)

structure Gen.projections.nzmg.Complex (α : Type) where
  re : α
  im : α
deriving Inhabited

def Gen.projections.nzmg.BF {α : Type} [Num α] : (Array (Gen.projections.nzmg.Complex α)) :=
  #[({ re := (0.7557853228 : α), im := (0.0 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (0.249204646 : α), im := (0.003371507 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (-0.001541739 : α), im := (0.041058560 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (-0.10162907 : α), im := (0.01727609 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (-0.26623489 : α), im := (-0.36249218 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (-0.6870983 : α), im := (-1.1651967 : α) } : (Gen.projections.nzmg.Complex α))]

def Gen.projections.nzmg.EPSLN {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.nzmg.EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

def Gen.projections.nzmg.FALSE_EASTING {α : Type} [Num α] : α :=
  (2510000.0 : α)

def Gen.projections.nzmg.FALSE_NORTHING {α : Type} [Num α] : α :=
  (6023150.0 : α)

structure Gen.projections.nzmg.Nzmg (α : Type) where
  frame : (Gen.engine.Frame α)
  lam0 : α
  phi0 : α
deriving Inhabited

def Gen.projections.nzmg.Nzmg.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.nzmg.Nzmg α)) : (α × α) :=
  ((Gen.projections.nzmg.AXIS (α := α) : α), Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Gen.projections.nzmg.RAD_TO_SEC5 {α : Type} [Num α] : α :=
  (2.062648062470963551564733573 : α)

def Gen.projections.nzmg.TPSI {α : Type} [Num α] : (Array α) :=
  #[(0.6399175073 : α), (-0.1358797613 : α), (0.063294409 : α), (-0.02526853 : α), (0.0117879 : α), (-0.0055161 : α),
    (0.0026906 : α), (-0.001333 : α), (0.00067 : α), (-0.00034 : α)]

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

def Gen.projections.nzmg.horner {α : Type} [Num α] (value : α) (coeff : (Array α)) : α := Id.run do
  let mut acc := Rs.idx coeff ((Int.ofNat coeff.size) - (1 : Int))
  for term in Rs.slice coeff.reverse (1 : Int) (Int.ofNat coeff.reverse.size) do
    acc := term + (value * acc)
  return acc * value

def Gen.projections.nzmg.zpoly1 {α : Type} [Num α] (z : (Gen.projections.nzmg.Complex α)) (coeff : (Array (Gen.projections.nzmg.Complex α))) : (Gen.projections.nzmg.Complex α) := Id.run do
  let mut a := Rs.idx coeff ((Int.ofNat coeff.size) - (1 : Int))
  for term in Rs.slice coeff.reverse (1 : Int) (Int.ofNat coeff.reverse.size) do
    let t := a.re
    a := ({ a with re := (term.re + (z.re * t)) - (z.im * a.im) } : (Gen.projections.nzmg.Complex α))
    a := ({ a with im := (term.im + (z.re * a.im)) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
  let t := a.re
  a := ({ a with re := (z.re * t) - (z.im * a.im) } : (Gen.projections.nzmg.Complex α))
  a := ({ a with im := (z.re * a.im) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
  return a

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

def Gen.projections.nzmg.SEC5_TO_RAD {α : Type} [Num α] : α :=
  (0.4848136811095359935899141023 : α)

def Gen.projections.nzmg.TPHI {α : Type} [Num α] : (Array α) :=
  #[(1.5627014243 : α), (0.5185406398 : α), (-0.03333098 : α), (-0.1052906 : α), (-0.0368594 : α), (0.007317 : α),
    (0.01220 : α), (0.00394 : α), (-0.0013 : α)]

def Gen.projections.nzmg.zpolyd1 {α : Type} [Num α] (z : (Gen.projections.nzmg.Complex α)) (coeff : (Array (Gen.projections.nzmg.Complex α))) : ((Gen.projections.nzmg.Complex α) × (Gen.projections.nzmg.Complex α)) := Id.run do
  let mut index := (Int.ofNat coeff.size) - (1 : Int)
  let mut a := Rs.idx coeff index
  let mut b := a
  let mut first := true
  for _ in [0:Rs.loopFuel] do
    if ¬ (index > (0 : Int)) then break
    if first = true then
      first := false
    else
      let t := b.re
      b := ({ b with re := (a.re + (z.re * t)) - (z.im * b.im) } : (Gen.projections.nzmg.Complex α))
      b := ({ b with im := (a.im + (z.re * b.im)) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
    index := index - (1 : Int)
    let t := a.re
    a := ({ a with re := ((Rs.idx coeff index).re + (z.re * t)) - (z.im * a.im) } : (Gen.projections.nzmg.Complex α))
    a := ({ a with im := ((Rs.idx coeff index).im + (z.re * a.im)) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
  let t := b.re
  b := ({ b with re := (a.re + (z.re * t)) - (z.im * b.im) } : (Gen.projections.nzmg.Complex α))
  b := ({ b with im := (a.im + (z.re * b.im)) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
  let t'1 := a.re
  a := ({ a with re := (z.re * t'1) - (z.im * a.im) } : (Gen.projections.nzmg.Complex α))
  a := ({ a with im := (z.re * a.im) + (z.im * t'1) } : (Gen.projections.nzmg.Complex α))
  return (a, b)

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

def Gen.projections.nzmg.Nzmg.toStep {α : Type} [Num α] (self : (Gen.projections.nzmg.Nzmg α)) : (Gen.engine.Step α) where
  forward := Gen.projections.nzmg.Nzmg.forward (α := α) self
  inverse := Gen.projections.nzmg.Nzmg.inverse (α := α) self
  input_kind := Gen.projections.nzmg.Nzmg.input_kind (α := α) self
  output_kind := Gen.projections.nzmg.Nzmg.output_kind (α := α) self

def Gen.projections.nzmg.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "nzmg" then
    return none
  return some (Gen.projections.nzmg.Nzmg.toStep (α := α) ({ frame := frame, lam0 := Rs.toRadians (173.0 : α), phi0 := -(Rs.toRadians (41.0 : α)) } : (Gen.projections.nzmg.Nzmg α)))

end ProjModel
