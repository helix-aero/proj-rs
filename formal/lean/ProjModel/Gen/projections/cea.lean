-- Written by formal/extract from src/projections/cea.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.cea.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_ts"]

def Gen.projections.cea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "cea" then (some (Gen.projections.cea.KEYS (α := α) : (Array String))) else none

structure Gen.projections.cea.Cea (α : Type) where
  k0 : α
  ellips : Bool
  e : α
  n : α
  es : α
  one_es : α
  qp : α
deriving Inhabited

def Gen.projections.cea.Cea.forward {α : Type} [Num α] (self : (Gen.projections.cea.Cea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let x := self.k0 * lam; let y := if self.ellips = true then (((0.5 : α) * ((Gen.projmath.authalic_q (α := α)) (Num.sin phi) self.e self.one_es)) / self.k0) else ((Num.sin phi) / self.k0); .ok (x, y))

def Gen.projections.cea.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.cea.Cea.inverse {α : Type} [Num α] (self : (Gen.projections.cea.Cea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let lam := x / self.k0
  if self.ellips = true then
    let beta := Num.asin ((((2.0 : α) * y) * self.k0) / self.qp)
    let phi := (Gen.projmath.authalic_inverse (α := α)) beta self.n self.e self.es self.one_es self.qp
    return (lam, phi)
  y := y * self.k0
  let t := Num.abs y
  if (t - (Gen.projections.cea.EPS (α := α) : α)) > (1.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let phi := if t ≥ (1.0 : α) then (if y < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)) else (Num.asin y)
  return (lam, phi)

def Gen.projections.cea.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "cea" then
    return none
  let mut k0 := frame.k0
  let ellips := decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α))
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_ts"
  match t'1 with
  | .some lat_ts =>
    k0 := Num.cos lat_ts
    if k0 < (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_ts")
    if ellips = true then
      let t := Num.sin lat_ts
      k0 := k0 / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * t) * t)))
  | _ =>
    pure ()
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth
  let qp := if ellips = true then ((Gen.projmath.authalic_q (α := α)) (1.0 : α) e one_es) else (0.0 : α)
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.cea.Cea.forward (α := α) ({ k0 := k0, ellips := ellips, e := e, n := Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, one_es := one_es, qp := qp } : (Gen.projections.cea.Cea α))) (Gen.projections.cea.Cea.inverse (α := α) ({ k0 := k0, ellips := ellips, e := e, n := Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, one_es := one_es, qp := qp } : (Gen.projections.cea.Cea α))))

end ProjModel
