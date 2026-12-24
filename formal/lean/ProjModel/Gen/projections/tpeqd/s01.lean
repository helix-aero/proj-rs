-- Written by formal/extract from src/projections/tpeqd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.tpeqd.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.tpeqd.acos_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aacos (α := α)) v)

def Gen.projections.tpeqd.Tpeqd.forward {α : Type} [Num α] (self : (Gen.projections.tpeqd.Tpeqd α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lam'1 := Gen.projections.tpeqd.Tpeqd.relative (α := α) self lam
  let sp := Num.sin phi
  let cp := Num.cos phi
  let dl1 := lam'1 + self.dlam2
  let dl2 := lam'1 - self.dlam2
  let t'2 ← (Gen.projections.tpeqd.acos_or (α := α)) ((self.sp1 * sp) + ((self.cp1 * cp) * (Num.cos dl1)))
  let mut z1 := t'2
  let t'3 ← (Gen.projections.tpeqd.acos_or (α := α)) ((self.sp2 * sp) + ((self.cp2 * cp) * (Num.cos dl2)))
  let mut z2 := t'3
  z1 := z1 * z1
  z2 := z2 * z2
  let t := z1 - z2
  let x := self.r2z0 * t
  let t'4 := self.z02 - t
  let mut y := self.r2z0 * ((Gen.projmath.asqrt (α := α)) ((((4.0 : α) * self.z02) * z2) - (t'4 * t'4)))
  if ((self.ccs * sp) - (cp * ((self.cs * (Num.sin dl1)) - (self.sc * (Num.sin dl2))))) < (0.0 : α) then
    y := -y
  return (x, y)

def Gen.projections.tpeqd.asin_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) v)

def Gen.projections.tpeqd.Tpeqd.inverse {α : Type} [Num α] (self : (Gen.projections.tpeqd.Tpeqd α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.tpeqd.Tpeqd.toKernel {α : Type} [Num α] (self : (Gen.projections.tpeqd.Tpeqd α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.tpeqd.Tpeqd.forward (α := α) self, inverse := Gen.projections.tpeqd.Tpeqd.inverse (α := α) self }
  base

end ProjModel
