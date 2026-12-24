-- Written by formal/extract from src/projections/chamb.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.chamb.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "chamb" then (some #["lat_1", "lon_1", "lat_2", "lon_2", "lat_3", "lon_3"]) else none

structure Gen.projections.chamb.Station (α : Type) where
  phi : α
  lam : α
  cosphi : α
  sinphi : α
  distance : α
  azimuth : α
  x : α
  y : α
deriving Inhabited

structure Gen.projections.chamb.Chamb (α : Type) where
  station : (Array (Gen.projections.chamb.Station α))
  x : α
  y : α
  beta_1 : α
  beta_2 : α
deriving Inhabited

def Gen.projections.chamb.THIRD {α : Type} [Num α] : α :=
  (1.0 : α) / (3.0 : α)

def Gen.projections.chamb.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

def Gen.projections.chamb.aacos {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.chamb.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (Num.pi : α) else (0.0 : α)
  return Num.acos value

def Gen.projections.chamb.lc {α : Type} [Num α] (b : α) (c : α) (a : α) : (Except Gen.engine.TransformError α) :=
  (Gen.projections.chamb.aacos (α := α)) (((0.5 : α) * (((b * b) + (c * c)) - (a * a))) / (b * c))

def Gen.projections.chamb.TOL {α : Type} [Num α] : α :=
  (1.0e-9 : α)

def Gen.projections.chamb.aasin {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.chamb.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin value

def Gen.projections.chamb.vect {α : Type} [Num α] (dphi : α) (c1 : α) (s1 : α) (c2 : α) (s2 : α) (dlam : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.chamb.Chamb.forward {α : Type} [Num α] (self : (Gen.projections.chamb.Chamb α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.chamb.Chamb.inverse {α : Type} [Num α] (self : (Gen.projections.chamb.Chamb α)) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

def Gen.projections.chamb.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "chamb" then
    return none
  let mut station := Array.replicate (Int.toNat (3 : Int)) ({ phi := (0.0 : α), lam := (0.0 : α), cosphi := (1.0 : α), sinphi := (0.0 : α), distance := (0.0 : α), azimuth := (0.0 : α), x := (0.0 : α), y := (0.0 : α) } : (Gen.projections.chamb.Station α))
  for t'2 in Rs.rangeI 0 (Int.ofNat station.size) do
    let index := t'2
    let t'5 := t'2
    let lat_key := Rs.idx #["lat_1", "lat_2", "lat_3"] index
    let lon_key := Rs.idx #["lon_1", "lon_2", "lon_3"] index
    let t'6 ← Gen.engine.Params.radians (α := α) params lat_key
    station := Rs.setIdx station t'5 ({ (Rs.idx station t'5) with phi := t'6.getD (0.0 : α) } : (Gen.projections.chamb.Station α))
    let t'7 ← Gen.engine.Params.radians (α := α) params lon_key
    let lon := t'7.getD (0.0 : α)
    station := Rs.setIdx station t'5 ({ (Rs.idx station t'5) with lam := (Gen.angle.adjlon (α := α)) (lon - frame.lam0) } : (Gen.projections.chamb.Station α))
    station := Rs.setIdx station t'5 ({ (Rs.idx station t'5) with cosphi := Num.cos (Rs.idx station t'5).phi } : (Gen.projections.chamb.Station α))
    station := Rs.setIdx station t'5 ({ (Rs.idx station t'5) with sinphi := Num.sin (Rs.idx station t'5).phi } : (Gen.projections.chamb.Station α))
  for index in Rs.rangeI (0 : Int) (3 : Int) do
    let next := if index = (2 : Int) then (0 : Int) else (index + (1 : Int))
    let t'8 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_1") ((Gen.projections.chamb.vect (α := α)) ((Rs.idx station next).phi - (Rs.idx station index).phi) (Rs.idx station index).cosphi (Rs.idx station index).sinphi (Rs.idx station next).cosphi (Rs.idx station next).sinphi ((Rs.idx station next).lam - (Rs.idx station index).lam))
    let leg := t'8
    if Num.eq leg.1 (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_1")
    station := Rs.setIdx station index ({ (Rs.idx station index) with distance := leg.1 } : (Gen.projections.chamb.Station α))
    station := Rs.setIdx station index ({ (Rs.idx station index) with azimuth := leg.2 } : (Gen.projections.chamb.Station α))
  let t'9 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_1") ((Gen.projections.chamb.lc (α := α)) (Rs.idx station (0 : Int)).distance (Rs.idx station (2 : Int)).distance (Rs.idx station (1 : Int)).distance)
  let beta_0 := t'9
  let t'10 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_1") ((Gen.projections.chamb.lc (α := α)) (Rs.idx station (0 : Int)).distance (Rs.idx station (1 : Int)).distance (Rs.idx station (2 : Int)).distance)
  let beta_1 := t'10
  let beta_2 := (Num.pi : α) - beta_0
  station := Rs.setIdx station (0 : Int) ({ (Rs.idx station (0 : Int)) with y := (Rs.idx station (2 : Int)).distance * (Num.sin beta_0) } : (Gen.projections.chamb.Station α))
  station := Rs.setIdx station (1 : Int) ({ (Rs.idx station (1 : Int)) with y := (Rs.idx station (0 : Int)).y } : (Gen.projections.chamb.Station α))
  let y := (2.0 : α) * (Rs.idx station (0 : Int)).y
  station := Rs.setIdx station (2 : Int) ({ (Rs.idx station (2 : Int)) with y := (0.0 : α) } : (Gen.projections.chamb.Station α))
  station := Rs.setIdx station (1 : Int) ({ (Rs.idx station (1 : Int)) with x := (0.5 : α) * (Rs.idx station (0 : Int)).distance } : (Gen.projections.chamb.Station α))
  station := Rs.setIdx station (0 : Int) ({ (Rs.idx station (0 : Int)) with x := -(Rs.idx station (1 : Int)).x } : (Gen.projections.chamb.Station α))
  station := Rs.setIdx station (2 : Int) ({ (Rs.idx station (2 : Int)) with x := (Rs.idx station (0 : Int)).x + ((Rs.idx station (2 : Int)).distance * (Num.cos beta_0)) } : (Gen.projections.chamb.Station α))
  let x := (Rs.idx station (2 : Int)).x
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.chamb.Chamb.forward (α := α) ({ station := station, x := x, y := y, beta_1 := beta_1, beta_2 := beta_2 } : (Gen.projections.chamb.Chamb α))) (Gen.projections.chamb.Chamb.inverse (α := α) ({ station := station, x := x, y := y, beta_1 := beta_1, beta_2 := beta_2 } : (Gen.projections.chamb.Chamb α))))

end ProjModel
