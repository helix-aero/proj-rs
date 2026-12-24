-- Written by formal/extract from src/projections/oea.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.oea.KEYS {α : Type} [Num α] : (Array String) :=
  #["n", "m", "theta"]

def Gen.projections.oea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "oea" then (some (Gen.projections.oea.KEYS (α := α) : (Array String))) else none

structure Gen.projections.oea.Oea (α : Type) where
  theta : α
  m : α
  n : α
  two_r_m : α
  two_r_n : α
  rm : α
  rn : α
  hm : α
  hn : α
  cp0 : α
  sp0 : α
deriving Inhabited

def Gen.projections.oea.acos_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aacos (α := α)) v)

def Gen.projections.oea.asin_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) v)

def Gen.projections.oea.Oea.forward {α : Type} [Num α] (self : (Gen.projections.oea.Oea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.oea.Oea.inverse {α : Type} [Num α] (self : (Gen.projections.oea.Oea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.oea.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "oea" then
    return none
  let t'1 ← Gen.engine.Params.number (α := α) params "n"
  let n := t'1.getD (0.0 : α)
  if n ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "n")
  let t'2 ← Gen.engine.Params.number (α := α) params "m"
  let m := t'2.getD (0.0 : α)
  if m ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "m")
  let t'3 ← Gen.engine.Params.radians (α := α) params "theta"
  let theta := t'3.getD (0.0 : α)
  let rn := (1.0 : α) / n
  let rm := (1.0 : α) / m
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.oea.Oea.forward (α := α) ({ theta := theta, m := m, n := n, two_r_m := (2.0 : α) * rm, two_r_n := (2.0 : α) * rn, rm := rm, rn := rn, hm := (0.5 : α) * m, hn := (0.5 : α) * n, cp0 := Num.cos frame.phi0, sp0 := Num.sin frame.phi0 } : (Gen.projections.oea.Oea α))) (Gen.projections.oea.Oea.inverse (α := α) ({ theta := theta, m := m, n := n, two_r_m := (2.0 : α) * rm, two_r_n := (2.0 : α) * rn, rm := rm, rn := rn, hm := (0.5 : α) * m, hn := (0.5 : α) * n, cp0 := Num.cos frame.phi0, sp0 := Num.sin frame.phi0 } : (Gen.projections.oea.Oea α))))

end ProjModel
