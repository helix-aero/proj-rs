-- Written by formal/extract from src/projections/qsc.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.qsc.Face where
  | Front
  | Right
  | Back
  | Left
  | Top
  | Bottom
deriving Inhabited, Repr, DecidableEq
def Gen.projections.qsc.Face.toIdx : Gen.projections.qsc.Face → Int
  | .Front => 0
  | .Right => 1
  | .Back => 2
  | .Left => 3
  | .Top => 4
  | .Bottom => 5

structure Gen.projections.qsc.Qsc (α : Type) where
  face : Gen.projections.qsc.Face
  ellipsoidal : Bool
  a : α
  b : α
  one_minus_f : α
  one_minus_f_sq : α
deriving Inhabited

inductive Gen.projections.qsc.Area where
  | A0
  | A1
  | A2
  | A3
deriving Inhabited, Repr, DecidableEq
def Gen.projections.qsc.Area.toIdx : Gen.projections.qsc.Area → Int
  | .A0 => 0
  | .A1 => 1
  | .A2 => 2
  | .A3 => 3

@[nospecialize] def Gen.projections.qsc.PI_HALFPI {α : Type} [Num α] : α :=
  (Num.pi : α) + (Rs.fracPi2 : α)

@[nospecialize] def Gen.projections.qsc.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.qsc.equat_theta {α : Type} [Num α] (phi : α) (y : α) (x : α) : (α × Gen.projections.qsc.Area) := Id.run do
  if phi < (Gen.projections.qsc.EPS10 (α := α) : α) then
    return ((0.0 : α), Gen.projections.qsc.Area.A0)
  let mut theta := Num.atan2 y x
  let mut t'1 : Gen.projections.qsc.Area := default
  if (Num.abs theta) ≤ (Rs.fracPi4 : α) then
    t'1 := Gen.projections.qsc.Area.A0
  else
    if (theta > (Rs.fracPi4 : α)) ∧ (theta ≤ ((Rs.fracPi2 : α) + (Rs.fracPi4 : α))) then
      theta := theta - (Rs.fracPi2 : α)
      t'1 := Gen.projections.qsc.Area.A1
    else
      if (theta > ((Rs.fracPi2 : α) + (Rs.fracPi4 : α))) ∨ (theta ≤ (-((Rs.fracPi2 : α) + (Rs.fracPi4 : α)))) then
        theta := if theta ≥ (0.0 : α) then (theta - (Num.pi : α)) else (theta + (Num.pi : α))
        t'1 := Gen.projections.qsc.Area.A2
      else
        theta := theta + (Rs.fracPi2 : α)
        t'1 := Gen.projections.qsc.Area.A3
  let area := t'1
  return (theta, area)

@[nospecialize] def Gen.projections.qsc.shift_lon {α : Type} [Num α] (longitude : α) (offset : α) : α := Id.run do
  let mut shifted := longitude + offset
  if shifted < (-(Num.pi : α)) then
    shifted := shifted + (Rs.tau : α)
  else
    if shifted > (Num.pi : α) then
      shifted := shifted - (Rs.tau : α)
  return shifted

@[nospecialize] def Gen.projections.qsc.Qsc.face_angles {α : Type} [Num α] (self : (Gen.projections.qsc.Qsc α)) (lat : α) (longitude : α) : (α × α × Gen.projections.qsc.Area) :=
  match self.face with | Gen.projections.qsc.Face.Top => (let phi := (Rs.fracPi2 : α) - lat; if (longitude ≥ (Rs.fracPi4 : α)) ∧ (longitude ≤ ((Rs.fracPi2 : α) + (Rs.fracPi4 : α))) then (phi, longitude - (Rs.fracPi2 : α), Gen.projections.qsc.Area.A0) else (if (longitude > ((Rs.fracPi2 : α) + (Rs.fracPi4 : α))) ∨ (longitude ≤ (-((Rs.fracPi2 : α) + (Rs.fracPi4 : α)))) then (let theta := if longitude > (0.0 : α) then (longitude - (Num.pi : α)) else (longitude + (Num.pi : α)); (phi, theta, Gen.projections.qsc.Area.A1)) else (if (longitude > (-((Rs.fracPi2 : α) + (Rs.fracPi4 : α)))) ∧ (longitude ≤ (-(Rs.fracPi4 : α))) then (phi, longitude + (Rs.fracPi2 : α), Gen.projections.qsc.Area.A2) else (phi, longitude, Gen.projections.qsc.Area.A3)))) | Gen.projections.qsc.Face.Bottom => (let phi := (Rs.fracPi2 : α) + lat; if (longitude ≥ (Rs.fracPi4 : α)) ∧ (longitude ≤ ((Rs.fracPi2 : α) + (Rs.fracPi4 : α))) then (phi, (-longitude) + (Rs.fracPi2 : α), Gen.projections.qsc.Area.A0) else (if (longitude < (Rs.fracPi4 : α)) ∧ (longitude ≥ (-(Rs.fracPi4 : α))) then (phi, -longitude, Gen.projections.qsc.Area.A1) else (if (longitude < (-(Rs.fracPi4 : α))) ∧ (longitude ≥ (-((Rs.fracPi2 : α) + (Rs.fracPi4 : α)))) then (phi, (-longitude) - (Rs.fracPi2 : α), Gen.projections.qsc.Area.A2) else (let theta := if longitude > (0.0 : α) then ((-longitude) + (Num.pi : α)) else ((-longitude) - (Num.pi : α)); (phi, theta, Gen.projections.qsc.Area.A3))))) | Gen.projections.qsc.Face.Front | Gen.projections.qsc.Face.Right | Gen.projections.qsc.Face.Back | Gen.projections.qsc.Face.Left => (let shifted := match self.face with | Gen.projections.qsc.Face.Right => (Gen.projections.qsc.shift_lon (α := α)) longitude (Rs.fracPi2 : α) | Gen.projections.qsc.Face.Back => (Gen.projections.qsc.shift_lon (α := α)) longitude (Num.pi : α) | Gen.projections.qsc.Face.Left => (Gen.projections.qsc.shift_lon (α := α)) longitude (-(Rs.fracPi2 : α)) | Gen.projections.qsc.Face.Front | Gen.projections.qsc.Face.Top | Gen.projections.qsc.Face.Bottom => longitude; let (sinlat, coslat) := (Num.sin lat, Num.cos lat); let (sinlon, coslon) := (Num.sin shifted, Num.cos shifted); let q := coslat * coslon; let r := coslat * sinlon; let s := sinlat; let (phi, y, x) := match self.face with | Gen.projections.qsc.Face.Front => (Num.acos q, s, r) | Gen.projections.qsc.Face.Right => (Num.acos r, s, -q) | Gen.projections.qsc.Face.Back => (Num.acos (-q), s, -r) | Gen.projections.qsc.Face.Left => (Num.acos (-r), s, q) | Gen.projections.qsc.Face.Top | Gen.projections.qsc.Face.Bottom => ((0.0 : α), (0.0 : α), (0.0 : α)); let (theta, area) := (Gen.projections.qsc.equat_theta (α := α)) phi y x; (phi, theta, area))

@[nospecialize] def Gen.projections.qsc.Qsc.invert_face {α : Type} [Num α] (self : (Gen.projections.qsc.Qsc α)) (cosphi : α) (theta : α) (area : Gen.projections.qsc.Area) : (α × α) := Id.run do
  match self.face with
  | Gen.projections.qsc.Face.Top =>
    let phi := (Rs.fracPi2 : α) - (Num.acos cosphi)
    let lam := match area with | Gen.projections.qsc.Area.A0 => theta + (Rs.fracPi2 : α) | Gen.projections.qsc.Area.A1 => (if theta < (0.0 : α) then (theta + (Num.pi : α)) else (theta - (Num.pi : α))) | Gen.projections.qsc.Area.A2 => theta - (Rs.fracPi2 : α) | Gen.projections.qsc.Area.A3 => theta
    return (lam, phi)
  | Gen.projections.qsc.Face.Bottom =>
    let phi := (Num.acos cosphi) - (Rs.fracPi2 : α)
    let lam := match area with | Gen.projections.qsc.Area.A0 => (-theta) + (Rs.fracPi2 : α) | Gen.projections.qsc.Area.A1 => -theta | Gen.projections.qsc.Area.A2 => (-theta) - (Rs.fracPi2 : α) | Gen.projections.qsc.Area.A3 => (if theta < (0.0 : α) then ((-theta) - (Num.pi : α)) else ((-theta) + (Num.pi : α)))
    return (lam, phi)
  | Gen.projections.qsc.Face.Front | Gen.projections.qsc.Face.Right | Gen.projections.qsc.Face.Back | Gen.projections.qsc.Face.Left =>
    let mut q := cosphi
    let mut t := q * q
    let mut s := if t ≥ (1.0 : α) then (0.0 : α) else ((Num.sqrt ((1.0 : α) - t)) * (Num.sin theta))
    t := t + (s * s)
    let mut r := if t ≥ (1.0 : α) then (0.0 : α) else (Num.sqrt ((1.0 : α) - t))
    match area with
    | Gen.projections.qsc.Area.A0 =>
      pure ()
    | Gen.projections.qsc.Area.A1 =>
      let swap := r
      r := -s
      s := swap
    | Gen.projections.qsc.Area.A2 =>
      r := -r
      s := -s
    | Gen.projections.qsc.Area.A3 =>
      let swap := r
      r := s
      s := -swap
    match self.face with
    | Gen.projections.qsc.Face.Right =>
      let swap := q
      q := -r
      r := swap
    | Gen.projections.qsc.Face.Back =>
      q := -q
      r := -r
    | Gen.projections.qsc.Face.Left =>
      let swap := q
      q := r
      r := -swap
    | Gen.projections.qsc.Face.Front | Gen.projections.qsc.Face.Top | Gen.projections.qsc.Face.Bottom =>
      pure ()
    let mut lam := Num.atan2 r q
    lam := match self.face with | Gen.projections.qsc.Face.Right => (Gen.projections.qsc.shift_lon (α := α)) lam (-(Rs.fracPi2 : α)) | Gen.projections.qsc.Face.Back => (Gen.projections.qsc.shift_lon (α := α)) lam (-(Num.pi : α)) | Gen.projections.qsc.Face.Left => (Gen.projections.qsc.shift_lon (α := α)) lam (Rs.fracPi2 : α) | Gen.projections.qsc.Face.Front | Gen.projections.qsc.Face.Top | Gen.projections.qsc.Face.Bottom => lam
    return (lam, (Num.acos (-s)) - (Rs.fracPi2 : α))

@[nospecialize] def Gen.projections.qsc.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "qsc" then (some #[]) else none

end ProjModel
