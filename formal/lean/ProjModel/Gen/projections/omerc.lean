-- Written by formal/extract from src/projections/omerc.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.omerc.KEYS {α : Type} [Num α] : (Array String) :=
  #["alpha", "gamma", "no_off", "no_uoff", "no_rot", "lonc",
    "lon_1", "lat_1", "lon_2", "lat_2"]

def Gen.projections.omerc.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "omerc" then (some (Gen.projections.omerc.KEYS (α := α) : (Array String))) else none

def Gen.projections.omerc.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

structure Gen.projections.omerc.Omerc (α : Type) where
  a : α
  b : α
  e_coef : α
  ar_b : α
  br_a : α
  r_b : α
  singam : α
  cosgam : α
  sinrot : α
  cosrot : α
  v_pole_n : α
  v_pole_s : α
  u_0 : α
  no_rot : Bool
  ecc : α
  shift : α
  over : Bool
deriving Inhabited

def Gen.projections.omerc.Omerc.relative {α : Type} [Num α] (self : (Gen.projections.omerc.Omerc α)) (lam : α) : α :=
  (let lam'1 := lam - self.shift; if self.over = true then lam'1 else ((Gen.angle.adjlon (α := α)) lam'1))

def Gen.projections.omerc.TOL {α : Type} [Num α] : α :=
  (1.0e-7 : α)

def Gen.projections.omerc.Omerc.forward {α : Type} [Num α] (self : (Gen.projections.omerc.Omerc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lam'1 := Gen.projections.omerc.Omerc.relative (α := α) self lam
  let mut t'2 : (α × α) := default
  if (Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) > (Gen.projections.omerc.EPS (α := α) : α) then
    let w := self.e_coef / (Num.powf ((Gen.projmath.tsfn (α := α)) phi (Num.sin phi) self.ecc) self.b)
    let s := (0.5 : α) * (w - ((1.0 : α) / w))
    let t := (0.5 : α) * (w + ((1.0 : α) / w))
    let v_sin := Num.sin (self.b * lam'1)
    let u_arg := ((s * self.singam) - (v_sin * self.cosgam)) / t
    if (Num.abs ((Num.abs u_arg) - (1.0 : α))) < (Gen.projections.omerc.EPS (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let v := ((0.5 : α) * self.ar_b) * (Num.ln (((1.0 : α) - u_arg) / ((1.0 : α) + u_arg)))
    let temp := Num.cos (self.b * lam'1)
    let u := if (Num.abs temp) < (Gen.projections.omerc.TOL (α := α) : α) then (self.a * lam'1) else (self.ar_b * (Num.atan2 ((s * self.cosgam) + (v_sin * self.singam)) temp))
    t'2 := (u, v)
  else
    let v := if phi > (0.0 : α) then self.v_pole_n else self.v_pole_s
    t'2 := (self.ar_b * phi, v)
  let (u, v) := t'2
  if self.no_rot = true then
    return (u, v)
  let u'3 := u - self.u_0
  return ((v * self.cosrot) + (u'3 * self.sinrot), (u'3 * self.cosrot) - (v * self.sinrot))

def Gen.projections.omerc.Omerc.inverse {α : Type} [Num α] (self : (Gen.projections.omerc.Omerc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let (u, v) := if self.no_rot = true then (x, y) else (((y * self.cosrot) + (x * self.sinrot)) + self.u_0, (x * self.cosrot) - (y * self.sinrot))
  let qp := Num.exp ((-self.br_a) * v)
  if Num.eq qp (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let sp := (0.5 : α) * (qp - ((1.0 : α) / qp))
  let tp := (0.5 : α) * (qp + ((1.0 : α) / qp))
  let vp := Num.sin (self.br_a * u)
  let up := ((vp * self.cosgam) + (sp * self.singam)) / tp
  let mut t'1 : (α × α) := default
  if (Num.abs ((Num.abs up) - (1.0 : α))) < (Gen.projections.omerc.EPS (α := α) : α) then
    t'1 := ((0.0 : α), if up < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α))
  else
    let ratio := self.e_coef / (Num.sqrt (((1.0 : α) + up) / ((1.0 : α) - up)))
    let t'2 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.phi2 (α := α)) (Num.powf ratio ((1.0 : α) / self.b)) self.ecc)
    let phi := t'2
    let lam := (-self.r_b) * (Num.atan2 ((sp * self.cosgam) - (vp * self.singam)) (Num.cos (self.br_a * u)))
    t'1 := (lam, phi)
  let (lam, phi) := t'1
  return (lam + self.shift, phi)

def Gen.projections.omerc.asin_arg {α : Type} [Num α] (v : α) (name : String) : (Except Gen.engine.CreateError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.CreateError.IllegalValue name) ((Gen.projmath.aasin (α := α)) v)

end ProjModel
