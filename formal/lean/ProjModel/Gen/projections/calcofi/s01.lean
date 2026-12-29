-- Written by formal/extract from src/projections/calcofi.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.calcofi.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.calcofi.Calcofi (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

@[nospecialize] def Gen.projections.calcofi.Calcofi.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : (α × α) :=
  ((1.0 : α), Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.projections.calcofi.Calcofi.unit_forward {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) ≤ (Gen.projections.calcofi.EPS10 (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let earth := self.frame.earth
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
  return (line, station)

@[nospecialize] def Gen.projections.calcofi.Calcofi.forward {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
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
  let t'1 ← Gen.projections.calcofi.Calcofi.unit_forward (α := α) self lam phi
  let (line, station) := t'1
  return ({ x := self.frame.fr_meter * line, y := self.frame.fr_meter * station, z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.calcofi.Calcofi.input_kind {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.calcofi.Calcofi.unit_inverse {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let earth := self.frame.earth; let sphere := decide (Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α)); let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth; let ry := (Gen.projections.calcofi.PT_O_PHI (α := α) : α) - (((Gen.projections.calcofi.LINE_TO_RAD (α := α) : α) * (x - (Gen.projections.calcofi.PT_O_LINE (α := α) : α))) * (Num.cos (Gen.projections.calcofi.ROTATION (α := α) : α))); let phi := ry - (((Gen.projections.calcofi.STATION_TO_RAD (α := α) : α) * (y - (Gen.projections.calcofi.PT_O_STATION (α := α) : α))) * (Num.sin (Gen.projections.calcofi.ROTATION (α := α) : α))); let oy := (Gen.projections.calcofi.mercator (α := α)) (Gen.projections.calcofi.PT_O_PHI (α := α) : α) e sphere; let rym := (Gen.projections.calcofi.mercator (α := α)) ry e sphere; let xym := (Gen.projections.calcofi.mercator (α := α)) phi e sphere; let l1 := (xym - oy) * (Num.tan (Gen.projections.calcofi.ROTATION (α := α) : α)); let l2 := (rym - xym) / ((Num.cos (Gen.projections.calcofi.ROTATION (α := α) : α)) * (Num.sin (Gen.projections.calcofi.ROTATION (α := α) : α))); .ok ((Gen.projections.calcofi.PT_O_LAMBDA (α := α) : α) - (l1 + l2), phi))

@[nospecialize] def Gen.projections.calcofi.Calcofi.inverse {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let to_meter := self.frame.to_meter
  let t'1 ← Gen.projections.calcofi.Calcofi.unit_inverse (α := α) self (to_meter * coord.x) (to_meter * coord.y)
  let (lam, phi) := t'1
  let mut phi := phi
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi self.frame.factor_one_es
  return ({ x := lam + self.frame.from_greenwich, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.calcofi.Calcofi.output_kind {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

@[nospecialize] def Gen.projections.calcofi.Calcofi.lam0 {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : α :=
  (0.0 : α)

@[nospecialize] def Gen.projections.calcofi.Calcofi.toUnitForward {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : (Gen.engine.UnitForward α) :=
  let base : (Gen.engine.UnitForward α) := { (default : (Gen.engine.UnitForward α)) with lam0 := Gen.projections.calcofi.Calcofi.lam0 (α := α) self, unit_forward := Gen.projections.calcofi.Calcofi.unit_forward (α := α) self, unit_inverse := Gen.projections.calcofi.Calcofi.unit_inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.calcofi.Calcofi.unit_projection {α : Type} [Num α] (self : (Gen.projections.calcofi.Calcofi α)) : (Option (Gen.engine.UnitProjection α)) :=
  some ({ frame := self.frame, forward := Gen.projections.calcofi.Calcofi.toUnitForward (α := α) self } : (Gen.engine.UnitProjection α))

end ProjModel
