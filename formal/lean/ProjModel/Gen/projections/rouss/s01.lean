-- Written by formal/extract from src/projections/rouss.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.rouss.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.rouss.Rouss.forward {α : Type} [Num α] (self : (Gen.projections.rouss.Rouss α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (cp, sp) := (Num.cos phi, Num.sin phi); let s := (Gen.projections.rouss.Mdist.forward (α := α) self.meridian phi) - self.s0; let s2 := s * s; let al := (lam * cp) / (Num.sqrt ((1.0 : α) - ((self.es * sp) * sp))); let al2 := al * al; let x := (self.k0 * al) * (((1.0 : α) + (s2 * (self.a1 + (s2 * self.a4)))) - (al2 * (((self.a2 + (s * self.a3)) + (s2 * self.a5)) + (al2 * self.a6)))); let y := self.k0 * ((al2 * (self.b1 + (al2 * self.b4))) + (s * ((((1.0 : α) + (al2 * (self.b3 - (al2 * self.b6)))) + (s2 * (self.b2 + (s2 * self.b8)))) + ((s * al2) * (self.b5 + (s * self.b7)))))); .ok (x, y))

@[nospecialize] def Gen.projections.rouss.Mdist.inverse {α : Type} [Num α] (self : (Gen.projections.rouss.Mdist α)) (distance : α) : (Except Gen.engine.TransformError α) := do
  let scale := (1.0 : α) / ((1.0 : α) - self.es)
  let mut phi := distance
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let sine := Num.sin phi
    let t := (1.0 : α) - ((self.es * sine) * sine)
    let delta := (((Gen.projections.rouss.Mdist.forward (α := α) self phi) - distance) * (t * (Num.sqrt t))) * scale
    phi := phi - delta
    if (Num.abs delta) < (1.0e-14 : α) then
      return phi
  throw Gen.engine.TransformError.OutsideDomain

@[nospecialize] def Gen.projections.rouss.Rouss.inverse {α : Type} [Num α] (self : (Gen.projections.rouss.Rouss α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x'1 := x / self.k0
  let y'2 := y / self.k0
  let x2 := x'1 * x'1
  let y2 := y'2 * y'2
  let al := x'1 * ((((1.0 : α) - (self.c1 * y2)) + (x2 * ((((self.c2 + (self.c3 * y'2)) - (self.c4 * x2)) + (self.c5 * y2)) - ((self.c7 * x2) * y'2)))) + (y2 * ((self.c6 * y2) - ((self.c8 * x2) * y'2))))
  let s := (self.s0 + (y'2 * ((1.0 : α) + (y2 * ((-self.d2) + (self.d8 * y2)))))) + (x2 * (((-self.d1) + (y'2 * ((-self.d3) + (y'2 * ((-self.d5) + (y'2 * ((-self.d7) + (y'2 * self.d11)))))))) + (x2 * ((self.d4 + (y'2 * (self.d6 + (y'2 * self.d10)))) - (x2 * self.d9)))))
  let t'3 ← Gen.projections.rouss.Mdist.inverse (α := α) self.meridian s
  let phi := t'3
  let sin_phi := Num.sin phi
  let lam := (al * (Num.sqrt ((1.0 : α) - ((self.es * sin_phi) * sin_phi)))) / (Num.cos phi)
  return (lam, phi)

@[nospecialize] def Gen.projections.rouss.Rouss.toKernel {α : Type} [Num α] (self : (Gen.projections.rouss.Rouss α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.rouss.Rouss.forward (α := α) self, inverse := Gen.projections.rouss.Rouss.inverse (α := α) self }
  base

end ProjModel
