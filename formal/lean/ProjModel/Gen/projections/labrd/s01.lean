-- Written by formal/extract from src/projections/labrd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.labrd.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.labrd.Labrd.forward {α : Type} [Num α] (self : (Gen.projections.labrd.Labrd α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let v1 := self.big_a * (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi))))
  let e_sin := self.e * (Num.sin phi)
  let v2 := (((0.5 : α) * self.e) * self.big_a) * (Num.ln (((1.0 : α) + e_sin) / ((1.0 : α) - e_sin)))
  let ps := (2.0 : α) * ((Num.atan (Num.exp ((v1 - v2) + self.c_shift))) - (Rs.fracPi4 : α))
  let i1 := ps - self.p0s
  let cosps := Num.cos ps
  let sinps := Num.sin ps
  let cosps2 := cosps * cosps
  let sinps2 := sinps * sinps
  let i4 := self.big_a * cosps
  let i2 := (((0.5 : α) * self.big_a) * i4) * sinps
  let i3 := (((i2 * self.big_a) * self.big_a) * (((5.0 : α) * cosps2) - sinps2)) / (12.0 : α)
  let mut i6 := (i4 * self.big_a) * self.big_a
  let i5 := (i6 * (cosps2 - sinps2)) / (6.0 : α)
  i6 := i6 * (((self.big_a * self.big_a) * ((((5.0 : α) * cosps2) * cosps2) + (sinps2 * (sinps2 - ((18.0 : α) * cosps2))))) / (120.0 : α))
  let t := lam * lam
  let mut x := (self.k_rg * lam) * (i4 + (t * (i5 + (t * i6))))
  let mut y := self.k_rg * (i1 + (t * (i2 + (t * i3))))
  let x2 := x * x
  let y2 := y * y
  let rot1 := (((3.0 : α) * x) * y2) - (x * x2)
  let rot2 := (y * y2) - (((3.0 : α) * x2) * y)
  x := x + ((self.ca * rot1) + (self.cb * rot2))
  y := y + ((self.ca * rot2) - (self.cb * rot1))
  return (x, y)

end ProjModel
