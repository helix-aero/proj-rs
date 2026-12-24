-- Written by formal/extract from src/projections/som.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.som.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) := Id.run do
  let mut t'1 : (Array String) := default
  match name with
  | "som" =>
    t'1 := #["inc_angle", "ps_rev", "asc_lon"]
  | "misrsom" =>
    t'1 := #["path"]
  | "lsat" =>
    t'1 := #["lsat", "path"]
  | _ =>
    return none
  return some t'1

def Gen.projections.som.DEG {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

def Gen.projections.som.PI_HALFPI {α : Type} [Num α] : α :=
  (4.71238898038468985769 : α)

structure Gen.projections.som.Series (α : Type) where
  a2 : α
  a4 : α
  b : α
  c1 : α
  c3 : α
deriving Inhabited

structure Gen.projections.som.Som (α : Type) where
  shift : α
  a2 : α
  a4 : α
  b : α
  c1 : α
  c3 : α
  q : α
  t : α
  u : α
  w : α
  p22 : α
  sa : α
  ca : α
  xj : α
  rlm : α
  rlm2 : α
  one_es : α
  es : α
  rone_es : α
deriving Inhabited

def Gen.projections.som.TOL {α : Type} [Num α] : α :=
  (1.0e-7 : α)

def Gen.projections.som.TWOPI_HALFPI {α : Type} [Num α] : α :=
  (7.85398163397448309616 : α)

def Gen.projections.som.Som.forward {α : Type} [Num α] (self : (Gen.projections.som.Som α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  let lam'1 := lam - self.shift
  if phi > (Rs.fracPi2 : α) then
    phi := (Rs.fracPi2 : α)
  else
    if phi < (-(Rs.fracPi2 : α)) then
      phi := -(Rs.fracPi2 : α)
  let mut lampp := if phi ≥ (0.0 : α) then (Rs.fracPi2 : α) else (Gen.projections.som.PI_HALFPI (α := α) : α)
  let tanphi := Num.tan phi
  let mut lamt : α := default
  let mut lamdp : α := default
  let mut l : Int := default
  let mut nn := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    let lamtp := lam'1 + (self.p22 * lampp)
    let cl := Num.cos lamtp
    let fac := if cl < (0.0 : α) then (lampp + ((Num.sin lampp) * (Rs.fracPi2 : α))) else (lampp - ((Num.sin lampp) * (Rs.fracPi2 : α)))
    let mut sav := lampp
    l := (50 : Int)
    for _ in [0:Rs.loopFuel] do
      lamt := lam'1 + (self.p22 * sav)
      let c := Num.cos lamt
      let lamt_sin := if (Num.abs c) < (Gen.projections.som.TOL (α := α) : α) then (lamt - (Gen.projections.som.TOL (α := α) : α)) else lamt
      let xlam := (((self.one_es * tanphi) * self.sa) + ((Num.sin lamt_sin) * self.ca)) / c
      lamdp := (Num.atan xlam) + fac
      if (Num.abs ((Num.abs sav) - (Num.abs lamdp))) < (Gen.projections.som.TOL (α := α) : α) then
        break
      sav := lamdp
      l := l - (1 : Int)
      if l < (0 : Int) then
        break
    nn := nn + (1 : Int)
    if ((l = (0 : Int)) ∨ (nn ≥ (3 : Int))) ∨ ((lamdp > self.rlm) ∧ (lamdp < self.rlm2)) then
      break
    if lamdp ≤ self.rlm then
      lampp := (Gen.projections.som.TWOPI_HALFPI (α := α) : α)
    else
      if lamdp ≥ self.rlm2 then
        lampp := (Rs.fracPi2 : α)
  if l = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  let sp := Num.sin phi
  let t'2 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) ((((self.one_es * self.ca) * sp) - ((self.sa * (Num.cos phi)) * (Num.sin lamt))) / (Num.sqrt ((1.0 : α) - ((self.es * sp) * sp)))))
  let phidp := t'2
  let tanph := Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phidp)))
  let sd := Num.sin lamdp
  let sdsq := sd * sd
  let s := ((self.p22 * self.sa) * (Num.cos lamdp)) * (Num.sqrt (((1.0 : α) + (self.t * sdsq)) / (((1.0 : α) + (self.w * sdsq)) * ((1.0 : α) + (self.q * sdsq)))))
  let d := Num.sqrt ((self.xj * self.xj) + (s * s))
  let x := (((self.b * lamdp) + (self.a2 * (Num.sin ((2.0 : α) * lamdp)))) + (self.a4 * (Num.sin (lamdp * (4.0 : α))))) - ((tanph * s) / d)
  let y := ((self.c1 * sd) + (self.c3 * (Num.sin (lamdp * (3.0 : α))))) + ((tanph * self.xj) / d)
  return (x, y)

def Gen.projections.som.Som.inverse {α : Type} [Num α] (self : (Gen.projections.som.Som α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lamdp := x / self.b
  let mut s : α := default
  let mut nn := (50 : Int)
  for _ in [0:Rs.loopFuel] do
    let sav := lamdp
    let sd := Num.sin lamdp
    let sdsq := sd * sd
    s := ((self.p22 * self.sa) * (Num.cos lamdp)) * (Num.sqrt (((1.0 : α) + (self.t * sdsq)) / (((1.0 : α) + (self.w * sdsq)) * ((1.0 : α) + (self.q * sdsq)))))
    lamdp := (((x + ((y * s) / self.xj)) - (self.a2 * (Num.sin ((2.0 : α) * lamdp)))) - (self.a4 * (Num.sin (lamdp * (4.0 : α))))) - ((s / self.xj) * ((self.c1 * (Num.sin lamdp)) + (self.c3 * (Num.sin (lamdp * (3.0 : α))))))
    lamdp := lamdp / self.b
    nn := nn - (1 : Int)
    if ((Num.abs (lamdp - sav)) < (Gen.projections.som.TOL (α := α) : α)) ∨ (nn = (0 : Int)) then
      break
  let sl := Num.sin lamdp
  let fac := Num.exp ((Num.sqrt ((1.0 : α) + (((s * s) / self.xj) / self.xj))) * ((y - (self.c1 * sl)) - (self.c3 * (Num.sin (lamdp * (3.0 : α))))))
  let phidp := (2.0 : α) * ((Num.atan fac) - (Rs.fracPi4 : α))
  let dd := sl * sl
  if (Num.abs (Num.cos lamdp)) < (Gen.projections.som.TOL (α := α) : α) then
    lamdp := lamdp - (Gen.projections.som.TOL (α := α) : α)
  let spp := Num.sin phidp
  let sppsq := spp * spp
  let denom := (1.0 : α) - (sppsq * ((1.0 : α) + self.u))
  if Num.eq denom (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let mut lamt := Num.atan ((((((1.0 : α) - (sppsq * self.rone_es)) * (Num.tan lamdp)) * self.ca) - (((spp * self.sa) * (Num.sqrt ((((1.0 : α) + (self.q * dd)) * ((1.0 : α) - sppsq)) - (sppsq * self.u)))) / (Num.cos lamdp))) / denom)
  let sign := if lamt ≥ (0.0 : α) then (1.0 : α) else (-1.0 : α)
  let scl := if (Num.cos lamdp) ≥ (0.0 : α) then (1.0 : α) else (-1.0 : α)
  lamt := lamt - (((Rs.fracPi2 : α) * ((1.0 : α) - scl)) * sign)
  let lam := (lamt - (self.p22 * lamdp)) + self.shift
  let mut t'1 : α := default
  if (Num.abs self.sa) < (Gen.projections.som.TOL (α := α) : α) then
    let t'2 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) (spp / (Num.sqrt ((self.one_es * self.one_es) + (self.es * sppsq)))))
    t'1 := t'2
  else
    t'1 := Num.atan ((((Num.tan lamdp) * (Num.cos lamt)) - (self.ca * (Num.sin lamt))) / (self.one_es * self.sa))
  let phi := t'1
  return (lam, phi)

def Gen.projections.som.TWOPI {α : Type} [Num α] : α :=
  (6.28318530717958647693 : α)

def Gen.projections.som.seraz0 {α : Type} [Num α] (series : (Gen.projections.som.Series α)) (lam_deg : α) (mult : α) (p22 : α) (sa : α) (ca : α) (t : α) (w : α) (q : α) (xj : α) : (Gen.projections.som.Series α) := Id.run do
  let mut series := series
  let lam := lam_deg * (Gen.projections.som.DEG (α := α) : α)
  let sd := Num.sin lam
  let sdsq := sd * sd
  let s := ((p22 * sa) * (Num.cos lam)) * (Num.sqrt (((1.0 : α) + (t * sdsq)) / (((1.0 : α) + (w * sdsq)) * ((1.0 : α) + (q * sdsq)))))
  let d_1 := (1.0 : α) + (q * sdsq)
  let h := (Num.sqrt (((1.0 : α) + (q * sdsq)) / ((1.0 : α) + (w * sdsq)))) * ((((1.0 : α) + (w * sdsq)) / (d_1 * d_1)) - (p22 * ca))
  let sq := Num.sqrt ((xj * xj) + (s * s))
  let mut fc := (mult * ((h * xj) - (s * s))) / sq
  series := ({ series with b := series.b + fc } : (Gen.projections.som.Series α))
  series := ({ series with a2 := series.a2 + (fc * (Num.cos (lam + lam))) } : (Gen.projections.som.Series α))
  series := ({ series with a4 := series.a4 + (fc * (Num.cos (lam * (4.0 : α)))) } : (Gen.projections.som.Series α))
  fc := ((mult * s) * (h + xj)) / sq
  series := ({ series with c1 := series.c1 + (fc * (Num.cos lam)) } : (Gen.projections.som.Series α))
  series := ({ series with c3 := series.c3 + (fc * (Num.cos (lam * (3.0 : α)))) } : (Gen.projections.som.Series α))
  return series

def Gen.projections.som.Som.new {α : Type} [Num α] (asc : α) (alf : α) (p22 : α) (rlm : α) (frame : (Gen.engine.Frame α)) : (Gen.projections.som.Som α) := Id.run do
  let mut ca := Num.cos alf
  if (Num.abs ca) < (1.0e-9 : α) then
    ca := (1.0e-9 : α)
  let sa := Num.sin alf
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth
  let rone_es := (1.0 : α) / one_es
  let esc := (es * ca) * ca
  let ess := (es * sa) * sa
  let mut w := ((1.0 : α) - esc) * rone_es
  w := (w * w) - (1.0 : α)
  let q := ess * rone_es
  let t := ((ess * ((2.0 : α) - es)) * rone_es) * rone_es
  let u := esc * rone_es
  let xj := (one_es * one_es) * one_es
  let mut series := ({ a2 := (0.0 : α), a4 := (0.0 : α), b := (0.0 : α), c1 := (0.0 : α), c3 := (0.0 : α) } : (Gen.projections.som.Series α))
  let t'2 := Gen.projections.som.seraz0 (α := α) series (0.0 : α) (1.0 : α) p22 sa ca t w q xj
  series := t'2
  let mut lam := (9.0 : α)
  for _ in [0:Rs.loopFuel] do
    if ¬ (lam ≤ (81.0 : α)) then break
    let t'4 := Gen.projections.som.seraz0 (α := α) series lam (4.0 : α) p22 sa ca t w q xj
    series := t'4
    lam := lam + (18.0 : α)
  lam := (18.0 : α)
  for _ in [0:Rs.loopFuel] do
    if ¬ (lam ≤ (72.0 : α)) then break
    let t'6 := Gen.projections.som.seraz0 (α := α) series lam (2.0 : α) p22 sa ca t w q xj
    series := t'6
    lam := lam + (18.0 : α)
  let t'8 := Gen.projections.som.seraz0 (α := α) series (90.0 : α) (1.0 : α) p22 sa ca t w q xj
  series := t'8
  return ({ shift := asc - frame.lam0, a2 := series.a2 / (30.0 : α), a4 := series.a4 / (60.0 : α), b := series.b / (30.0 : α), c1 := series.c1 / (15.0 : α), c3 := series.c3 / (45.0 : α), q := q, t := t, u := u, w := w, p22 := p22, sa := sa, ca := ca, xj := xj, rlm := rlm, rlm2 := rlm + (Gen.projections.som.TWOPI (α := α) : α), one_es := one_es, es := es, rone_es := rone_es } : (Gen.projections.som.Som α))

def Gen.projections.som.require_range {α : Type} [Num α] (value : α) (lo : α) (hi : α) (name : String) : (Except Gen.engine.CreateError α) :=
  if (value < lo) ∨ (value > hi) then (.error (Gen.engine.CreateError.IllegalValue name)) else (.ok value)

end ProjModel
