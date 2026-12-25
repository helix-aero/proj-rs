-- Written by formal/extract from src/projections/oea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.oea.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.oea.acos_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aacos (α := α)) v)

@[nospecialize] def Gen.projections.oea.asin_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) v)

@[nospecialize] def Gen.projections.oea.Oea.forward {α : Type} [Num α] (self : (Gen.projections.oea.Oea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let cp := Num.cos phi
  let sp := Num.sin phi
  let cl := Num.cos lam
  let az := ((Gen.projmath.aatan2 (α := α)) (cp * (Num.sin lam)) ((self.cp0 * sp) - ((self.sp0 * cp) * cl))) + self.theta
  let t'1 ← (Gen.projections.oea.acos_or (α := α)) ((self.sp0 * sp) + ((self.cp0 * cp) * cl))
  let shz := Num.sin ((0.5 : α) * t'1)
  let t'2 ← (Gen.projections.oea.asin_or (α := α)) (shz * (Num.sin az))
  let m := t'2
  let t'3 ← (Gen.projections.oea.asin_or (α := α)) (((shz * (Num.cos az)) * (Num.cos m)) / (Num.cos (m * self.two_r_m)))
  let n := t'3
  let y := self.n * (Num.sin (n * self.two_r_n))
  let x := ((self.m * (Num.sin (m * self.two_r_m))) * (Num.cos n)) / (Num.cos (n * self.two_r_n))
  return (x, y)

@[nospecialize] def Gen.projections.oea.Oea.inverse {α : Type} [Num α] (self : (Gen.projections.oea.Oea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.oea.asin_or (α := α)) (y * self.rn)
  let n := self.hn * t'1
  let t'2 ← (Gen.projections.oea.asin_or (α := α)) (((x * self.rm) * (Num.cos (n * self.two_r_n))) / (Num.cos n))
  let m := self.hm * t'2
  let xp := (2.0 : α) * (Num.sin m)
  let yp := (((2.0 : α) * (Num.sin n)) * (Num.cos (m * self.two_r_m))) / (Num.cos m)
  let az := ((Gen.projmath.aatan2 (α := α)) xp yp) - self.theta
  let caz := Num.cos az
  let t'3 ← (Gen.projections.oea.asin_or (α := α)) ((0.5 : α) * (Num.hypot xp yp))
  let z := (2.0 : α) * t'3
  let sz := Num.sin z
  let cz := Num.cos z
  let t'4 ← (Gen.projections.oea.asin_or (α := α)) ((self.sp0 * cz) + ((self.cp0 * sz) * caz))
  let phi := t'4
  let lam := (Gen.projmath.aatan2 (α := α)) (sz * (Num.sin az)) ((self.cp0 * cz) - ((self.sp0 * sz) * caz))
  return (lam, phi)

@[nospecialize] def Gen.projections.oea.Oea.toKernel {α : Type} [Num α] (self : (Gen.projections.oea.Oea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.oea.Oea.forward (α := α) self, inverse := Gen.projections.oea.Oea.inverse (α := α) self }
  base

end ProjModel
