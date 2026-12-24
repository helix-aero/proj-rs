-- Written by formal/extract from src/projections/labrd.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.labrd.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "labrd" then (some #["azi"]) else none

def Gen.projections.labrd.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

structure Gen.projections.labrd.Labrd (α : Type) where
  k_rg : α
  p0s : α
  big_a : α
  c_shift : α
  ca : α
  cb : α
  cc : α
  cd : α
  e : α
  k0 : α
  phi0 : α
  one_es : α
deriving Inhabited

def Gen.projections.labrd.Labrd.forward {α : Type} [Num α] (self : (Gen.projections.labrd.Labrd α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.labrd.Labrd.inverse {α : Type} [Num α] (self : (Gen.projections.labrd.Labrd α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  let x2 := x * x
  let y2 := y * y
  let v1 := (((3.0 : α) * x) * y2) - (x * x2)
  let v2 := (y * y2) - (((3.0 : α) * x2) * y)
  let v3 := x * ((((5.0 : α) * y2) * y2) + (x2 * (((-10.0 : α) * y2) + x2)))
  let v4 := y * ((((5.0 : α) * x2) * x2) + (y2 * (((-10.0 : α) * x2) + y2)))
  x := x + (((((-self.ca) * v1) - (self.cb * v2)) + (self.cc * v3)) + (self.cd * v4))
  y := y + ((((self.cb * v1) - (self.ca * v2)) - (self.cd * v3)) + (self.cc * v4))
  let ps := self.p0s + (y / self.k_rg)
  let mut pe := (ps + self.phi0) - self.p0s
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let v1'1 := self.big_a * (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * pe))))
    let tpe := self.e * (Num.sin pe)
    let v2'2 := (((0.5 : α) * self.e) * self.big_a) * (Num.ln (((1.0 : α) + tpe) / ((1.0 : α) - tpe)))
    let t := ps - ((2.0 : α) * ((Num.atan (Num.exp ((v1'1 - v2'2) + self.c_shift))) - (Rs.fracPi4 : α)))
    pe := pe + t
    if (Num.abs t) < (Gen.projections.labrd.EPS (α := α) : α) then
      break
  let e_sin := self.e * (Num.sin pe)
  let t := (1.0 : α) - (e_sin * e_sin)
  let rectified := self.one_es / (t * (Num.sqrt t))
  let tan_ps := Num.tan ps
  let t2 := tan_ps * tan_ps
  let scale := self.k_rg * self.k_rg
  let mut d := (rectified * self.k0) * self.k_rg
  let i7 := tan_ps / ((2.0 : α) * d)
  let i8 := (tan_ps * ((5.0 : α) + ((3.0 : α) * t2))) / (((24.0 : α) * d) * scale)
  d := ((Num.cos ps) * self.k_rg) * self.big_a
  let i9 := (1.0 : α) / d
  d := d * scale
  let i10 := ((1.0 : α) + ((2.0 : α) * t2)) / ((6.0 : α) * d)
  let i11 := ((5.0 : α) + (t2 * ((28.0 : α) + ((24.0 : α) * t2)))) / (((120.0 : α) * d) * scale)
  let x2'3 := x * x
  let phi := pe + (x2'3 * ((-i7) + (i8 * x2'3)))
  let lam := x * (i9 + (x2'3 * ((-i10) + (x2'3 * i11))))
  return (lam, phi)

def Gen.projections.labrd.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "labrd" then
    return none
  if Num.eq frame.phi0 (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_0: lat_0 should be different from 0")
  let t'1 ← Gen.engine.Params.radians (α := α) params "azi"
  let azi := t'1.getD (0.0 : α)
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth
  let sinp := Num.sin frame.phi0
  let t := (1.0 : α) - ((es * sinp) * sinp)
  let n_radius := (1.0 : α) / (Num.sqrt t)
  let radius := (one_es * n_radius) / t
  let k_rg := frame.k0 * (Num.sqrt (n_radius * radius))
  let p0s := Num.atan ((Num.sqrt (radius / n_radius)) * (Num.tan frame.phi0))
  let big_a := sinp / (Num.sin p0s)
  let e_sin := e * sinp
  let c_shift := (((((0.5 : α) * e) * big_a) * (Num.ln (((1.0 : α) + e_sin) / ((1.0 : α) - e_sin)))) - (big_a * (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * frame.phi0)))))) + (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * p0s))))
  let double := azi + azi
  let mut cb := (1.0 : α) / (((12.0 : α) * k_rg) * k_rg)
  let ca := ((1.0 : α) - (Num.cos double)) * cb
  cb := cb * (Num.sin double)
  let cc := (3.0 : α) * ((ca * ca) - (cb * cb))
  let cd := ((6.0 : α) * ca) * cb
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.labrd.Labrd.forward (α := α) ({ k_rg := k_rg, p0s := p0s, big_a := big_a, c_shift := c_shift, ca := ca, cb := cb, cc := cc, cd := cd, e := e, k0 := frame.k0, phi0 := frame.phi0, one_es := one_es } : (Gen.projections.labrd.Labrd α))) (Gen.projections.labrd.Labrd.inverse (α := α) ({ k_rg := k_rg, p0s := p0s, big_a := big_a, c_shift := c_shift, ca := ca, cb := cb, cc := cc, cd := cd, e := e, k0 := frame.k0, phi0 := frame.phi0, one_es := one_es } : (Gen.projections.labrd.Labrd α))))

end ProjModel
