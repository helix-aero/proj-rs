-- Written by formal/extract from src/projections/chamb.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.chamb.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.chamb.aacos {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.chamb.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (Num.pi : α) else (0.0 : α)
  return Num.acos value

@[nospecialize] def Gen.projections.chamb.lc {α : Type} [Num α] (b : α) (c : α) (a : α) : (Except Gen.engine.TransformError α) :=
  (Gen.projections.chamb.aacos (α := α)) (((0.5 : α) * (((b * b) + (c * c)) - (a * a))) / (b * c))

@[nospecialize] def Gen.projections.chamb.aasin {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.chamb.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin value

@[nospecialize] def Gen.projections.chamb.vect {α : Type} [Num α] (dphi : α) (c1 : α) (s1 : α) (c2 : α) (s2 : α) (dlam : α) : (Except Gen.engine.TransformError (α × α)) := do
  let cdl := Num.cos dlam
  let mut t'1 : α := default
  if ((Num.abs dphi) > (1.0 : α)) ∨ ((Num.abs dlam) > (1.0 : α)) then
    let t'2 ← (Gen.projections.chamb.aacos (α := α)) ((s1 * s2) + ((c1 * c2) * cdl))
    t'1 := t'2
  else
    let dp := Num.sin ((0.5 : α) * dphi)
    let dl := Num.sin ((0.5 : α) * dlam)
    let t'3 ← (Gen.projections.chamb.aasin (α := α)) (Num.sqrt ((dp * dp) + (((c1 * c2) * dl) * dl)))
    t'1 := (2.0 : α) * t'3
  let mut distance := t'1
  let mut t'4 : α := default
  if (Num.abs distance) > (Gen.projections.chamb.TOL (α := α) : α) then
    t'4 := Num.atan2 (c2 * (Num.sin dlam)) ((c1 * s2) - ((s1 * c2) * cdl))
  else
    distance := (0.0 : α)
    t'4 := (0.0 : α)
  let azimuth := t'4
  return (distance, azimuth)

@[nospecialize] def Gen.projections.chamb.Chamb.forward {α : Type} [Num α] (self : (Gen.projections.chamb.Chamb α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let (sinphi, cosphi) := (Num.sin phi, Num.cos phi)
  let mut legs := Array.replicate (Int.toNat (3 : Int)) ((0.0 : α), (0.0 : α))
  for (index, station) in self.station.mapIdx fun k x => ((k : Int), x) do
    let t'1 ← (Gen.projections.chamb.vect (α := α)) (phi - station.phi) station.cosphi station.sinphi cosphi sinphi (lam - station.lam)
    let leg := t'1
    if Num.eq leg.1 (0.0 : α) then
      return (station.x, station.y)
    legs := Rs.setIdx legs index (leg.1, (Gen.angle.adjlon (α := α)) (leg.2 - station.azimuth))
  let mut x := self.x
  let mut y := self.y
  for index in Rs.rangeI (0 : Int) (3 : Int) do
    let next := if index = (2 : Int) then (0 : Int) else (index + (1 : Int))
    let t'2 ← (Gen.projections.chamb.lc (α := α)) (Rs.idx self.station index).distance (Rs.idx legs index).1 (Rs.idx legs next).1
    let mut angle := t'2
    if (Rs.idx legs index).2 < (0.0 : α) then
      angle := -angle
    let distance := (Rs.idx legs index).1
    if index = (0 : Int) then
      x := x + (distance * (Num.cos angle))
      y := y - (distance * (Num.sin angle))
    else
      if index = (1 : Int) then
        angle := self.beta_1 - angle
        x := x - (distance * (Num.cos angle))
        y := y - (distance * (Num.sin angle))
      else
        angle := self.beta_2 - angle
        x := x + (distance * (Num.cos angle))
        y := y + (distance * (Num.sin angle))
  return (x * (Gen.projections.chamb.THIRD (α := α) : α), y * (Gen.projections.chamb.THIRD (α := α) : α))

@[nospecialize] def Gen.projections.chamb.Chamb.inverse {α : Type} [Num α] (self : (Gen.projections.chamb.Chamb α)) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.chamb.Chamb.toKernel {α : Type} [Num α] (self : (Gen.projections.chamb.Chamb α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.chamb.Chamb.forward (α := α) self, inverse := Gen.projections.chamb.Chamb.inverse (α := α) self }
  base

end ProjModel
