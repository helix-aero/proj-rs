-- Written by formal/extract from src/projections/ellip.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.ellip.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ellip.Gstmerc.forward {α : Type} [Num α] (self : (Gen.projections.ellip.Gstmerc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let l := self.n1 * lam; let ls := self.c + (self.n1 * (Num.ln ((Gen.projmath.tsfn (α := α)) (-phi) (-(Num.sin phi)) self.e))); let sin_ls1 := (Num.sin l) / (Num.cosh ls); let ls1 := Num.ln ((Gen.projmath.tsfn (α := α)) (-(Num.asin sin_ls1)) (-sin_ls1) (0.0 : α)); .ok (self.n2 * ls1, self.ys + (self.n2 * (Num.atan ((Num.sinh ls) / (Num.cos l))))))

@[nospecialize] def Gen.projections.ellip.Gstmerc.inverse {α : Type} [Num α] (self : (Gen.projections.ellip.Gstmerc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let xn := x / self.n2
  let yn := (y - self.ys) / self.n2
  let l := Num.atan ((Num.sinh xn) / (Num.cos yn))
  let sin_c := (Num.sin yn) / (Num.cosh xn)
  let lc := Num.ln ((Gen.projmath.tsfn (α := α)) (-(Num.asin sin_c)) (-sin_c) (0.0 : α))
  let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.phi2 (α := α)) (Num.exp ((lc - self.c) / self.n1)) self.e)
  let phi := -t'1
  return (l / self.n1, phi)

@[nospecialize] def Gen.projections.ellip.Gstmerc.toKernel {α : Type} [Num α] (self : (Gen.projections.ellip.Gstmerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ellip.Gstmerc.forward (α := α) self, inverse := Gen.projections.ellip.Gstmerc.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.ellip.asin_or {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) value)

@[nospecialize] def Gen.projections.ellip.asin_side {α : Type} [Num α] (sine : α) (cosine : α) : (Except Gen.engine.TransformError α) := do
  let t'1 ← (Gen.projections.ellip.asin_or (α := α)) sine
  let angle := t'1
  return if cosine < (0.0 : α) then ((Num.copysign (Num.pi : α) angle) - angle) else angle

@[nospecialize] def Gen.projections.ellip.Somerc.forward {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let sp := self.e * (Num.sin phi)
  let phip := ((2.0 : α) * (Num.atan (Num.exp ((self.c * ((Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi)))) - (self.hlf_e * (Num.ln (((1.0 : α) + sp) / ((1.0 : α) - sp)))))) + self.k)))) - (Rs.fracPi2 : α)
  let lamp := self.c * lam
  let cp := Num.cos phip
  let t'1 ← (Gen.projections.ellip.asin_or (α := α)) ((self.cosp0 * (Num.sin phip)) - ((self.sinp0 * cp) * (Num.cos lamp)))
  let phipp := t'1
  let side := (self.sinp0 * (Num.sin phip)) + ((self.cosp0 * cp) * (Num.cos lamp))
  let t'2 ← (Gen.projections.ellip.asin_side (α := α)) ((cp * (Num.sin lamp)) / (Num.cos phipp)) side
  let lampp := t'2
  return (self.kr * lampp, self.kr * (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phipp)))))

@[nospecialize] def Gen.projections.ellip.Somerc.inverse {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let phipp := (2.0 : α) * ((Num.atan (Num.exp (y / self.kr))) - (Rs.fracPi4 : α))
  let lampp := x / self.kr
  let cp := Num.cos phipp
  let t'1 ← (Gen.projections.ellip.asin_or (α := α)) ((self.cosp0 * (Num.sin phipp)) + ((self.sinp0 * cp) * (Num.cos lampp)))
  let mut phip := t'1
  let side := ((self.cosp0 * cp) * (Num.cos lampp)) - (self.sinp0 * (Num.sin phipp))
  let t'2 ← (Gen.projections.ellip.asin_side (α := α)) ((cp * (Num.sin lampp)) / (Num.cos phip)) side
  let lamp := t'2
  let con := (self.k - (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phip))))) / self.c
  let mut guard := (6 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let esp := self.e * (Num.sin phip)
    let delp := ((((con + (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phip))))) - (self.hlf_e * (Num.ln (((1.0 : α) + esp) / ((1.0 : α) - esp))))) * ((1.0 : α) - (esp * esp))) * (Num.cos phip)) * self.rone_es
    phip := phip - delp
    if (Num.abs delp) < (1.0e-10 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lamp / self.c, phip)

@[nospecialize] def Gen.projections.ellip.Somerc.toKernel {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ellip.Somerc.forward (α := α) self, inverse := Gen.projections.ellip.Somerc.inverse (α := α) self }
  base

end ProjModel
