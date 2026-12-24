-- Written by formal/extract from src/projections/ocea.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.ocea.KEYS {α : Type} [Num α] : (Array String) :=
  #["alpha", "lonc", "lat_1", "lat_2", "lon_1", "lon_2"]

def Gen.projections.ocea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "ocea" then (some (Gen.projections.ocea.KEYS (α := α) : (Array String))) else none

structure Gen.projections.ocea.Ocea (α : Type) where
  rok : α
  rtk : α
  sinphi : α
  cosphi : α
  shift : α
  over : Bool
deriving Inhabited

def Gen.projections.ocea.Ocea.relative {α : Type} [Num α] (self : (Gen.projections.ocea.Ocea α)) (lam : α) : α :=
  (let lam'1 := lam - self.shift; if self.over = true then lam'1 else ((Gen.angle.adjlon (α := α)) lam'1))

def Gen.projections.ocea.Ocea.forward {α : Type} [Num α] (self : (Gen.projections.ocea.Ocea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lam'1 := Gen.projections.ocea.Ocea.relative (α := α) self lam
  let sinlam := Num.sin lam'1
  let t := Num.cos lam'1
  let mut x := Num.atan ((((Num.tan phi) * self.cosphi) + (self.sinphi * sinlam)) / t)
  if t < (0.0 : α) then
    x := x + (Num.pi : α)
  x := x * self.rtk
  let y := self.rok * ((self.sinphi * (Num.sin phi)) - ((self.cosphi * (Num.cos phi)) * sinlam))
  return (x, y)

def Gen.projections.ocea.Ocea.inverse {α : Type} [Num α] (self : (Gen.projections.ocea.Ocea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  y := y / self.rok
  x := x / self.rtk
  let t := Num.sqrt ((1.0 : α) - (y * y))
  let s := Num.sin x
  let phi := Num.asin ((y * self.sinphi) + ((t * self.cosphi) * s))
  let lam := Num.atan2 (((t * self.sinphi) * s) - (y * self.cosphi)) (t * (Num.cos x))
  return (lam + self.shift, phi)

def Gen.projections.ocea.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "ocea" then
    return none
  let mut t'1 : (α × α) := default
  if (Gen.engine.Params.flag (α := α) params "alpha") = true then
    let t'2 ← Gen.engine.Params.radians (α := α) params "alpha"
    let alpha := (Num.pi : α) + (t'2.getD (0.0 : α))
    let t'3 ← Gen.engine.Params.radians (α := α) params "lonc"
    let lonz := t'3.getD (0.0 : α)
    let lam_p := (Num.atan2 (-(Num.cos alpha)) ((-(Num.sin frame.phi0)) * (Num.sin alpha))) + lonz
    let phi_p := Num.asin ((Num.cos frame.phi0) * (Num.sin alpha))
    t'1 := (lam_p, phi_p)
  else
    let t'4 ← Gen.engine.Params.radians (α := α) params "lat_1"
    let phi1 := t'4.getD (0.0 : α)
    let t'5 ← Gen.engine.Params.radians (α := α) params "lat_2"
    let phi2 := t'5.getD (0.0 : α)
    let t'6 ← Gen.engine.Params.radians (α := α) params "lon_1"
    let lam1 := t'6.getD (0.0 : α)
    let t'7 ← Gen.engine.Params.radians (α := α) params "lon_2"
    let lam2 := t'7.getD (0.0 : α)
    let y := (((Num.cos phi1) * (Num.sin phi2)) * (Num.cos lam1)) - (((Num.sin phi1) * (Num.cos phi2)) * (Num.cos lam2))
    let x := (((Num.sin phi1) * (Num.cos phi2)) * (Num.sin lam2)) - (((Num.cos phi1) * (Num.sin phi2)) * (Num.sin lam1))
    let mut lam_p := Num.atan2 y x
    if Num.eq lam1 (-(Rs.fracPi2 : α)) then
      lam_p := -lam_p
    let cos_diff := Num.cos (lam_p - lam1)
    let tan_phi1 := Num.tan phi1
    let phi_p := if Num.eq tan_phi1 (0.0 : α) then (if cos_diff ≥ (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)) else (Num.atan ((-cos_diff) / tan_phi1))
    t'1 := (lam_p, phi_p)
  let (lam_p, phi_p) := t'1
  let lam0 := lam_p + (Rs.fracPi2 : α)
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.ocea.Ocea.forward (α := α) ({ rok := (1.0 : α) / frame.k0, rtk := frame.k0, sinphi := Num.sin phi_p, cosphi := Num.cos phi_p, shift := lam0 - frame.lam0, over := frame.over } : (Gen.projections.ocea.Ocea α))) (Gen.projections.ocea.Ocea.inverse (α := α) ({ rok := (1.0 : α) / frame.k0, rtk := frame.k0, sinphi := Num.sin phi_p, cosphi := Num.cos phi_p, shift := lam0 - frame.lam0, over := frame.over } : (Gen.projections.ocea.Ocea α))))

end ProjModel
