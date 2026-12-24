-- Written by formal/extract from src/projections/ocea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.ocea.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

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

def Gen.projections.ocea.Ocea.toKernel {α : Type} [Num α] (self : (Gen.projections.ocea.Ocea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ocea.Ocea.forward (α := α) self, inverse := Gen.projections.ocea.Ocea.inverse (α := α) self }
  base

end ProjModel
