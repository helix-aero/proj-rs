-- Written by formal/extract from src/projections/tpeqd.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.engine
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.tpeqd

def KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lon_1", "lat_2", "lon_2"]

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "tpeqd" then (some (Gen.projections.tpeqd.KEYS (α := α) : (Array String))) else none

structure Tpeqd (α : Type) where
  cp1 : α
  sp1 : α
  cp2 : α
  sp2 : α
  ccs : α
  cs : α
  sc : α
  r2z0 : α
  z02 : α
  dlam2 : α
  hz0 : α
  thz0 : α
  rhshz0 : α
  ca : α
  sa : α
  lp : α
  lamc : α
  shift : α
  over : Bool
deriving Inhabited

def Tpeqd.relative {α : Type} [Num α] (self : (Gen.projections.tpeqd.Tpeqd α)) (lam : α) : α :=
  (let lam := lam - self.shift; if self.over = true then lam else ((Gen.angle.adjlon (α := α)) lam))

def acos_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aacos (α := α)) v)

def Tpeqd.forward {α : Type} [Num α] (self : (Gen.projections.tpeqd.Tpeqd α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lam := Gen.projections.tpeqd.Tpeqd.relative (α := α) self lam
  let sp := Num.sin phi
  let cp := Num.cos phi
  let dl1 := lam + self.dlam2
  let dl2 := lam - self.dlam2
  let t'1 ← (Gen.projections.tpeqd.acos_or (α := α)) ((self.sp1 * sp) + ((self.cp1 * cp) * (Num.cos dl1)))
  let mut z1 := t'1
  let t'2 ← (Gen.projections.tpeqd.acos_or (α := α)) ((self.sp2 * sp) + ((self.cp2 * cp) * (Num.cos dl2)))
  let mut z2 := t'2
  z1 := z1 * z1
  z2 := z2 * z2
  let t := z1 - z2
  let x := self.r2z0 * t
  let t := self.z02 - t
  let mut y := self.r2z0 * ((Gen.projmath.asqrt (α := α)) ((((4.0 : α) * self.z02) * z2) - (t * t)))
  if ((self.ccs * sp) - (cp * ((self.cs * (Num.sin dl1)) - (self.sc * (Num.sin dl2))))) < (0.0 : α) then
    y := -y
  return (x, y)

def asin_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) v)

def Tpeqd.inverse {α : Type} [Num α] (self : (Gen.projections.tpeqd.Tpeqd α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let cz1 := Num.cos (Num.hypot y (x + self.hz0))
  let cz2 := Num.cos (Num.hypot y (x - self.hz0))
  let s := cz1 + cz2
  let d := cz1 - cz2
  let mut lam := -(Num.atan2 d (s * self.thz0))
  let t'1 ← (Gen.projections.tpeqd.acos_or (α := α)) ((Num.hypot (self.thz0 * s) d) * self.rhshz0)
  let mut phi := t'1
  if y < (0.0 : α) then
    phi := -phi
  let sp := Num.sin phi
  let cp := Num.cos phi
  lam := lam - self.lp
  let side := Num.cos lam
  let t'2 ← (Gen.projections.tpeqd.asin_or (α := α)) ((self.sa * sp) + ((self.ca * cp) * side))
  phi := t'2
  lam := (Num.atan2 (cp * (Num.sin lam)) (((self.sa * cp) * side) - (self.ca * sp))) + self.lamc
  return (lam + self.shift, phi)

def build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "tpeqd" then
    return none
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let phi1 := t'1.getD (0.0 : α)
  let t'2 ← Gen.engine.Params.radians (α := α) params "lon_1"
  let lam1 := t'2.getD (0.0 : α)
  let t'3 ← Gen.engine.Params.radians (α := α) params "lat_2"
  let phi2 := t'3.getD (0.0 : α)
  let t'4 ← Gen.engine.Params.radians (α := α) params "lon_2"
  let lam2 := t'4.getD (0.0 : α)
  if (Num.eq phi1 phi2) ∧ (Num.eq lam1 lam2) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let lam0 := (Gen.angle.adjlon (α := α)) ((0.5 : α) * (lam1 + lam2))
  let mut dlam2 := (Gen.angle.adjlon (α := α)) (lam2 - lam1)
  let cp1 := Num.cos phi1
  let cp2 := Num.cos phi2
  let sp1 := Num.sin phi1
  let sp2 := Num.sin phi2
  let cs := cp1 * sp2
  let sc := sp1 * cp2
  let ccs := (cp1 * cp2) * (Num.sin dlam2)
  let along := cs - (sc * (Num.cos dlam2))
  let z02 := Num.atan2 (Num.hypot (cp2 * (Num.sin dlam2)) along) ((sp1 * sp2) + ((cp1 * cp2) * (Num.cos dlam2)))
  if (Num.eq z02 (0.0 : α)) ∨ ((Num.eq (Num.abs phi1) (Rs.fracPi2 : α)) ∧ (Num.eq (Num.abs phi2) (Rs.fracPi2 : α))) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let hz0 := (0.5 : α) * z02
  let a12 := Num.atan2 (cp2 * (Num.sin dlam2)) along
  let t'5 ← Except.mapError (fun (() : Unit) => Gen.engine.CreateError.IllegalValue "lat_1") ((Gen.projmath.aasin (α := α)) (cp1 * (Num.sin a12)))
  let pp := t'5
  let lp := (Gen.angle.adjlon (α := α)) ((Num.atan2 (cp1 * (Num.cos a12)) sp1) - hz0)
  dlam2 := dlam2 * (0.5 : α)
  let lamc := ((Rs.fracPi2 : α) - (Num.atan2 ((Num.sin a12) * sp1) (Num.cos a12))) - dlam2
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.tpeqd.Tpeqd.forward (α := α) ({ cp1 := cp1, sp1 := sp1, cp2 := cp2, sp2 := sp2, ccs := ccs, cs := cs, sc := sc, r2z0 := (0.5 : α) / z02, z02 := z02 * z02, dlam2 := dlam2, hz0 := hz0, thz0 := Num.tan hz0, rhshz0 := (0.5 : α) / (Num.sin hz0), ca := Num.cos pp, sa := Num.sin pp, lp := lp, lamc := lamc, shift := lam0 - frame.lam0, over := frame.over } : (Gen.projections.tpeqd.Tpeqd α))) (Gen.projections.tpeqd.Tpeqd.inverse (α := α) ({ cp1 := cp1, sp1 := sp1, cp2 := cp2, sp2 := sp2, ccs := ccs, cs := cs, sc := sc, r2z0 := (0.5 : α) / z02, z02 := z02 * z02, dlam2 := dlam2, hz0 := hz0, thz0 := Num.tan hz0, rhshz0 := (0.5 : α) / (Num.sin hz0), ca := Num.cos pp, sa := Num.sin pp, lp := lp, lamc := lamc, shift := lam0 - frame.lam0, over := frame.over } : (Gen.projections.tpeqd.Tpeqd α))))

end Gen.projections.tpeqd

end ProjModel
