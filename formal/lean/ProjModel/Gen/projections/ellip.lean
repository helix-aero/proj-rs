-- Written by formal/extract from src/projections/ellip.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.ellip.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if (name = "somerc") ∨ (name = "gstmerc") then (some #[]) else none

structure Gen.projections.ellip.Gstmerc (α : Type) where
  c : α
  n1 : α
  n2 : α
  ys : α
  e : α
deriving Inhabited

def Gen.projections.ellip.Gstmerc.forward {α : Type} [Num α] (self : (Gen.projections.ellip.Gstmerc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let l := self.n1 * lam; let ls := self.c + (self.n1 * (Num.ln ((Gen.projmath.tsfn (α := α)) (-phi) (-(Num.sin phi)) self.e))); let sin_ls1 := (Num.sin l) / (Num.cosh ls); let ls1 := Num.ln ((Gen.projmath.tsfn (α := α)) (-(Num.asin sin_ls1)) (-sin_ls1) (0.0 : α)); .ok (self.n2 * ls1, self.ys + (self.n2 * (Num.atan ((Num.sinh ls) / (Num.cos l))))))

def Gen.projections.ellip.Gstmerc.inverse {α : Type} [Num α] (self : (Gen.projections.ellip.Gstmerc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let xn := x / self.n2
  let yn := (y - self.ys) / self.n2
  let l := Num.atan ((Num.sinh xn) / (Num.cos yn))
  let sin_c := (Num.sin yn) / (Num.cosh xn)
  let lc := Num.ln ((Gen.projmath.tsfn (α := α)) (-(Num.asin sin_c)) (-sin_c) (0.0 : α))
  let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.phi2 (α := α)) (Num.exp ((lc - self.c) / self.n1)) self.e)
  let phi := -t'1
  return (l / self.n1, phi)

structure Gen.projections.ellip.Somerc (α : Type) where
  k : α
  c : α
  hlf_e : α
  kr : α
  cosp0 : α
  sinp0 : α
  e : α
  rone_es : α
deriving Inhabited

def Gen.projections.ellip.asin_or {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) value)

def Gen.projections.ellip.Somerc.forward {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let sp := self.e * (Num.sin phi)
  let phip := ((2.0 : α) * (Num.atan (Num.exp ((self.c * ((Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi)))) - (self.hlf_e * (Num.ln (((1.0 : α) + sp) / ((1.0 : α) - sp)))))) + self.k)))) - (Rs.fracPi2 : α)
  let lamp := self.c * lam
  let cp := Num.cos phip
  let t'1 ← (Gen.projections.ellip.asin_or (α := α)) ((self.cosp0 * (Num.sin phip)) - ((self.sinp0 * cp) * (Num.cos lamp)))
  let phipp := t'1
  let t'2 ← (Gen.projections.ellip.asin_or (α := α)) ((cp * (Num.sin lamp)) / (Num.cos phipp))
  let lampp := t'2
  return (self.kr * lampp, self.kr * (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phipp)))))

def Gen.projections.ellip.Somerc.inverse {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let phipp := (2.0 : α) * ((Num.atan (Num.exp (y / self.kr))) - (Rs.fracPi4 : α))
  let lampp := x / self.kr
  let cp := Num.cos phipp
  let t'1 ← (Gen.projections.ellip.asin_or (α := α)) ((self.cosp0 * (Num.sin phipp)) + ((self.sinp0 * cp) * (Num.cos lampp)))
  let mut phip := t'1
  let t'2 ← (Gen.projections.ellip.asin_or (α := α)) ((cp * (Num.sin lampp)) / (Num.cos phip))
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

def Gen.projections.ellip.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let earth := frame.earth
  let mut t'1 : (Gen.engine.Step α) := default
  match name with
  | "somerc" =>
    let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
    let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
    let phi0 := frame.phi0
    let hlf_e := (0.5 : α) * e
    let cp := Num.powi (Num.cos phi0) (2 : Int)
    let rone_es := (1.0 : α) / (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth)
    let c := Num.sqrt ((1.0 : α) + (((es * cp) * cp) * rone_es))
    let mut sp := Num.sin phi0
    let sinp0 := sp / c
    let t'3 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_0") ((Gen.projections.ellip.asin_or (α := α)) sinp0)
    let phip0 := t'3
    sp := sp * e
    let k := (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phip0)))) - (c * ((Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi0)))) - (hlf_e * (Num.ln (((1.0 : α) + sp) / ((1.0 : α) - sp))))))
    let kr := (frame.k0 * (Num.sqrt (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth))) / ((1.0 : α) - (sp * sp))
    let kernel := ({ k := k, c := c, hlf_e := hlf_e, kr := kr, cosp0 := Num.cos phip0, sinp0 := sinp0, e := e, rone_es := rone_es } : (Gen.projections.ellip.Somerc α))
    t'1 := Gen.engine.classic_step (α := α) frame (Gen.projections.ellip.Somerc.forward (α := α) kernel) (Gen.projections.ellip.Somerc.inverse (α := α) kernel)
  | "gstmerc" =>
    let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
    let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
    let phi0 := frame.phi0
    let n1 := Num.sqrt ((1.0 : α) + ((es * (Num.powi (Num.cos phi0) (4 : Int))) / ((1.0 : α) - es)))
    let phic := Num.asin ((Num.sin phi0) / n1)
    let c := (Num.ln ((Gen.projmath.tsfn (α := α)) (-phic) ((-(Num.sin phi0)) / n1) (0.0 : α))) - (n1 * (Num.ln ((Gen.projmath.tsfn (α := α)) (-phi0) (-(Num.sin phi0)) e)))
    let n2 := (frame.k0 * (Num.sqrt (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth))) / ((1.0 : α) - (es * (Num.powi (Num.sin phi0) (2 : Int))))
    t'1 := Gen.engine.classic_step (α := α) frame (Gen.projections.ellip.Gstmerc.forward (α := α) ({ c := c, n1 := n1, n2 := n2, ys := (-n2) * phic, e := e } : (Gen.projections.ellip.Gstmerc α))) (Gen.projections.ellip.Gstmerc.inverse (α := α) ({ c := c, n1 := n1, n2 := n2, ys := (-n2) * phic, e := e } : (Gen.projections.ellip.Gstmerc α)))
  | _ =>
    return none
  let built := t'1
  return some built

end ProjModel
