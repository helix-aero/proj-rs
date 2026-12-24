-- Written by formal/extract from src/projections/calcofi.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.calcofi.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "calcofi" then (some #[]) else none

structure Gen.projections.calcofi.Calcofi (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

def Gen.projections.calcofi.Calcofi.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : (α × α) :=
  ((1.0 : α), Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Gen.projections.calcofi.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.calcofi.EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

def Gen.projections.calcofi.PT_O_LAMBDA {α : Type} [Num α] : α :=
  (-2.1144663887911301 : α)

def Gen.projections.calcofi.PT_O_LINE {α : Type} [Num α] : α :=
  (80.0 : α)

def Gen.projections.calcofi.PT_O_PHI {α : Type} [Num α] : α :=
  (0.59602993955606354 : α)

def Gen.projections.calcofi.PT_O_STATION {α : Type} [Num α] : α :=
  (60.0 : α)

def Gen.projections.calcofi.RAD_TO_DEG {α : Type} [Num α] : α :=
  (57.295779513082321 : α)

def Gen.projections.calcofi.ROTATION {α : Type} [Num α] : α :=
  (0.52359877559829882 : α)

def Gen.projections.calcofi.mercator {α : Type} [Num α] (phi : α) (e : α) (sphere : Bool) : α :=
  if sphere = true then (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi)))) else (-(Num.ln ((Gen.projmath.tsfn (α := α)) phi (Num.sin phi) e)))

def Gen.projections.calcofi.Calcofi.forward {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  if (¬ ((Num.isFinite coord.x) = true)) ∨ (¬ ((Num.isFinite coord.y) = true)) then
    throw Gen.engine.TransformError.NonFinite
  let mut phi := coord.y
  if (Num.abs phi) > (Rs.fracPi2 : α) then
    if phi > (0.0 : α) then
      if (phi - (Rs.fracPi2 : α)) > (Gen.projections.calcofi.EPS_LAT (α := α) : α) then
        throw Gen.engine.TransformError.InvalidCoord
      phi := (Rs.fracPi2 : α)
    else
      if (phi - (Rs.fracPi2 : α)) < (-(Gen.projections.calcofi.EPS_LAT (α := α) : α)) then
        throw Gen.engine.TransformError.InvalidCoord
      else
        phi := -(Rs.fracPi2 : α)
  let earth := self.frame.earth
  if self.frame.geoc = true then
    let limit := (Rs.fracPi2 : α) - (1.0e-9 : α)
    if ((Num.abs phi) ≤ limit) ∧ (¬ Num.eq (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth) (1.0 : α)) then
      phi := Num.atan ((Num.tan phi) / (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth))
  let lam := coord.x - self.frame.from_greenwich
  if (Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) ≤ (Gen.projections.calcofi.EPS10 (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let sphere := decide (Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α))
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
  let y := (Gen.projections.calcofi.mercator (α := α)) phi e sphere
  let oy := (Gen.projections.calcofi.mercator (α := α)) (Gen.projections.calcofi.PT_O_PHI (α := α) : α) e sphere
  let l1 := (y - oy) * (Num.tan (Gen.projections.calcofi.ROTATION (α := α) : α))
  let l2 := ((-lam) - l1) + (Gen.projections.calcofi.PT_O_LAMBDA (α := α) : α)
  let mut ry := ((l2 * (Num.cos (Gen.projections.calcofi.ROTATION (α := α) : α))) * (Num.sin (Gen.projections.calcofi.ROTATION (α := α) : α))) + y
  let mut t'1 : α := default
  if sphere = true then
    t'1 := (Rs.fracPi2 : α) - ((2.0 : α) * (Num.atan (Num.exp (-ry))))
  else
    let t'2 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.phi2 (α := α)) (Num.exp (-ry)) e)
    t'1 := t'2
  ry := t'1
  let line := (Gen.projections.calcofi.PT_O_LINE (α := α) : α) - ((((Gen.projections.calcofi.RAD_TO_DEG (α := α) : α) * (ry - (Gen.projections.calcofi.PT_O_PHI (α := α) : α))) * (5.0 : α)) / (Num.cos (Gen.projections.calcofi.ROTATION (α := α) : α)))
  let station := (Gen.projections.calcofi.PT_O_STATION (α := α) : α) + ((((Gen.projections.calcofi.RAD_TO_DEG (α := α) : α) * (ry - phi)) * (15.0 : α)) / (Num.sin (Gen.projections.calcofi.ROTATION (α := α) : α)))
  return ({ x := line, y := station, z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.calcofi.Calcofi.input_kind {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.calcofi.LINE_TO_RAD {α : Type} [Num α] : α :=
  (0.0034906585039886592 : α)

def Gen.projections.calcofi.STATION_TO_RAD {α : Type} [Num α] : α :=
  (0.0011635528346628863 : α)

def Gen.projections.calcofi.Calcofi.inverse {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let earth := self.frame.earth
  let sphere := decide (Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α))
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
  let ry := (Gen.projections.calcofi.PT_O_PHI (α := α) : α) - (((Gen.projections.calcofi.LINE_TO_RAD (α := α) : α) * (coord.x - (Gen.projections.calcofi.PT_O_LINE (α := α) : α))) * (Num.cos (Gen.projections.calcofi.ROTATION (α := α) : α)))
  let phi := ry - (((Gen.projections.calcofi.STATION_TO_RAD (α := α) : α) * (coord.y - (Gen.projections.calcofi.PT_O_STATION (α := α) : α))) * (Num.sin (Gen.projections.calcofi.ROTATION (α := α) : α)))
  let oy := (Gen.projections.calcofi.mercator (α := α)) (Gen.projections.calcofi.PT_O_PHI (α := α) : α) e sphere
  let rym := (Gen.projections.calcofi.mercator (α := α)) ry e sphere
  let xym := (Gen.projections.calcofi.mercator (α := α)) phi e sphere
  let l1 := (xym - oy) * (Num.tan (Gen.projections.calcofi.ROTATION (α := α) : α))
  let l2 := (rym - xym) / ((Num.cos (Gen.projections.calcofi.ROTATION (α := α) : α)) * (Num.sin (Gen.projections.calcofi.ROTATION (α := α) : α)))
  return ({ x := ((Gen.projections.calcofi.PT_O_LAMBDA (α := α) : α) - (l1 + l2)) + self.frame.from_greenwich, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.calcofi.Calcofi.output_kind {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

def Gen.projections.calcofi.Calcofi.toStep {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : (Gen.engine.Step α) where
  forward := Gen.projections.calcofi.Calcofi.forward (α := α) self
  inverse := Gen.projections.calcofi.Calcofi.inverse (α := α) self
  input_kind := Gen.projections.calcofi.Calcofi.input_kind (α := α) self
  output_kind := Gen.projections.calcofi.Calcofi.output_kind (α := α) self

def Gen.projections.calcofi.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  if name = "calcofi" then (.ok (some (Gen.projections.calcofi.Calcofi.toStep (α := α) ({ frame := frame } : (Gen.projections.calcofi.Calcofi α))))) else (.ok none)

end ProjModel
