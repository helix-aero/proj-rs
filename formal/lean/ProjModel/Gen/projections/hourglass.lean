-- Written by formal/extract from src/projections/hourglass.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.hourglass.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "hourglass" then (some #["n", "s", "outinvalid"]) else none

structure Gen.projections.hourglass.Hourglass (α : Type) where
  n : α
  np1 : α
  sqrts : α
  l : α
  l_nm1_n : α
  l_1mn : α
  qp : α
  outinvalid : Int
  ellips : Bool
  en : α
  e : α
  es : α
  one_es : α
deriving Inhabited

def Gen.projections.hourglass.Hourglass.forward {α : Type} [Num α] (self : (Gen.projections.hourglass.Hourglass α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let beta := if self.ellips = true then ((Gen.projmath.authalic_forward (α := α)) phi (Num.sin phi) self.en self.e self.one_es self.qp) else phi; let sign := if phi ≥ (0.0 : α) then (1.0 : α) else (-1.0 : α); let q := self.qp * (Num.abs (Num.sin beta)); let lead := ((Rs.fracPi2 : α) * self.np1) / self.n; let x := ((lam / self.sqrts) / (Num.pi : α)) * (Num.powf ((lead * (Num.powf self.l (self.n - (1.0 : α)))) * q) ((1.0 : α) / self.np1)); let y := (sign * self.sqrts) * (Num.powf ((lead * (Num.powf self.l (((1.0 : α) - self.n) / self.n))) * q) (self.n / self.np1)); .ok (x, y))

def Gen.projections.hourglass.LAM_SLOP {α : Type} [Num α] : α :=
  (1.0e-7 : α)

def Gen.projections.hourglass.ORIGIN_Y {α : Type} [Num α] : α :=
  (1.0e-8 : α)

def Gen.projections.hourglass.Hourglass.inverse {α : Type} [Num α] (self : (Gen.projections.hourglass.Hourglass α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs y) ≤ (Gen.projections.hourglass.ORIGIN_Y (α := α) : α) then
    return ((0.0 : α), (0.0 : α))
  let sign := if y ≥ (0.0 : α) then (1.0 : α) else (-1.0 : α)
  let t := Num.powf ((Num.abs y) / self.sqrts) (self.np1 / self.n)
  let sinbeta := (((((t * self.n) / self.np1) / (Num.pi : α)) * (2.0 : α)) / self.qp) * self.l_nm1_n
  if sinbeta > (1.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let u := (((((self.n / self.np1) / (Num.pi : α)) * (2.0 : α)) / self.qp) * self.l_1mn) / sinbeta
  let lam := ((x * (Num.pi : α)) * self.sqrts) * (Num.powf u ((1.0 : α) / self.np1))
  let beta := Num.asin sinbeta
  let mut phi := if self.ellips = true then ((Gen.projmath.authalic_inverse (α := α)) beta self.en self.e self.es self.one_es self.qp) else beta
  phi := phi * sign
  if self.outinvalid ≠ (0 : Int) then
    let limit := ((((Num.ofInt self.outinvalid : α) * (2.0 : α)) - (1.0 : α)) * (Num.pi : α)) + (Gen.projections.hourglass.LAM_SLOP (α := α) : α)
    if (Num.abs lam) > limit then
      throw Gen.engine.TransformError.OutsideDomain
  return (lam, phi)

def Gen.projections.hourglass.positive_param {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError α) := do
  let mut t'1 : α := default
  if (Gen.engine.Params.flag (α := α) params key) = true then
    let t'2 ← Gen.engine.Params.number (α := α) params key
    t'1 := t'2.getD (0.0 : α)
  else
    t'1 := (1.0 : α)
  let value := t'1
  if value ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue key)
  else
    return value

def Gen.projections.hourglass.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "hourglass" then
    return none
  let t'1 ← (Gen.projections.hourglass.positive_param (α := α)) params "n"
  let n := t'1
  let t'2 ← (Gen.projections.hourglass.positive_param (α := α)) params "s"
  let s := t'2
  let mut t'3 : Int := default
  if (Gen.engine.Params.flag (α := α) params "outinvalid") = true then
    let t'4 ← Gen.engine.Params.integer (α := α) params "outinvalid"
    t'3 := t'4.getD (0 : Int)
  else
    t'3 := (1 : Int)
  let outinvalid := t'3
  let np1 := n + (1.0 : α)
  let earth := frame.earth
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
  let (l, qp, ellips) := if ¬ Num.eq e (0.0 : α) then (let factor := (1.0 : α) + (((Gen.ellipsoid.Ellipsoid.one_es (α := α) earth) / e) * (Num.atanh e)); let l := Num.sqrt ((((Rs.fracPi2 : α) * np1) / n) * factor); (l, (Gen.projmath.authalic_q (α := α)) (1.0 : α) e (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth), true)) else (Num.sqrt (((Num.pi : α) * np1) / n), (2.0 : α), false)
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.hourglass.Hourglass.forward (α := α) ({ n := n, np1 := np1, sqrts := Num.sqrt s, l := l, l_nm1_n := Num.powf l ((n - (1.0 : α)) / n), l_1mn := Num.powf l ((1.0 : α) - n), qp := qp, outinvalid := outinvalid, ellips := ellips, en := Gen.ellipsoid.Ellipsoid.n' (α := α) earth, e := e, es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) earth } : (Gen.projections.hourglass.Hourglass α))) (Gen.projections.hourglass.Hourglass.inverse (α := α) ({ n := n, np1 := np1, sqrts := Num.sqrt s, l := l, l_nm1_n := Num.powf l ((n - (1.0 : α)) / n), l_1mn := Num.powf l ((1.0 : α) - n), qp := qp, outinvalid := outinvalid, ellips := ellips, en := Gen.ellipsoid.Ellipsoid.n' (α := α) earth, e := e, es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) earth } : (Gen.projections.hourglass.Hourglass α))))

end ProjModel
