-- Written by formal/extract from src/geodesic.rs, src/geodesic_c.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.geodesic.Geodesic (α : Type) where
  a : α
  f : α
  f1 : α
  ep2 : α
  n : α
  b : α
  e2 : α
  c2 : α
  etol2 : α
  a3x : (Array α)
  c3x : (Array α)
  c4x : (Array α)
deriving Inhabited

structure Gen.geodesic.GeodesicLine (α : Type) where
  lat1 : α
  lon1 : α
  azi1 : α
  salp1 : α
  calp1 : α
  a : α
  b : α
  c2 : α
  f : α
  f1 : α
  salp0 : α
  calp0 : α
  k2 : α
  ssig1 : α
  csig1 : α
  dn1 : α
  stau1 : α
  ctau1 : α
  somg1 : α
  comg1 : α
  a1m1 : α
  a2m1 : α
  a3c : α
  b11 : α
  b21 : α
  b31 : α
  c1a : (Array α)
  c1pa : (Array α)
  c2a : (Array α)
  c3a : (Array α)
  a4 : α
  b41 : α
  c4a : (Array α)
  a13 : α
  s13 : α
  caps : Int
deriving Inhabited

def Gen.geodesic.CAP_C1 {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (0 : Int)

def Gen.geodesic.CAP_C1P {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (1 : Int)

def Gen.geodesic.CAP_C2 {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (2 : Int)

def Gen.geodesic.CAP_C3 {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (3 : Int)

def Gen.geodesic.CAP_C4 {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (4 : Int)

def Gen.geodesic.GEOD_AZIMUTH {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (9 : Int)

def Gen.geodesic.GEOD_DISTANCE_IN {α : Type} [Num α] : Int :=
  Rs.bitOr (Rs.bitOr (Rs.shl (1 : Int) (11 : Int)) (Gen.geodesic.CAP_C1 (α := α) : Int)) (Gen.geodesic.CAP_C1P (α := α) : Int)

def Gen.geodesic.GEOD_LATITUDE {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (7 : Int)

def Gen.geodesic.GEOD_LONGITUDE {α : Type} [Num α] : Int :=
  Rs.bitOr (Rs.shl (1 : Int) (8 : Int)) (Gen.geodesic.CAP_C3 (α := α) : Int)

def Gen.geodesic.GEOD_LONG_UNROLL {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (15 : Int)

def Gen.geodesic.N_SERIES {α : Type} [Num α] : Int :=
  (6 : Int)

def Gen.geodesic.polyvalx {α : Type} [Num α] (n : Int) (p : (Array α)) (x : α) : α := Id.run do
  let mut index := (0 : Int)
  let mut t'1 : α := default
  if n < (0 : Int) then
    t'1 := (0.0 : α)
  else
    index := (1 : Int)
    t'1 := Rs.idx p (0 : Int)
  let mut y := t'1
  let mut left := n
  for _ in [0:Rs.loopFuel] do
    left := left - (1 : Int)
    if left < (0 : Int) then
      break
    y := (y * x) + (Rs.idx p index)
    index := index + (1 : Int)
  return y

def Gen.geodesic.Geodesic.a3f {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) (eps : α) : α :=
  (Gen.geodesic.polyvalx (α := α)) (((if (-(2 ^ 31)) ≤ (Gen.geodesic.N_SERIES (α := α) : Int) ∧ (Gen.geodesic.N_SERIES (α := α) : Int) ≤ (2 ^ 31 - 1) then Except.ok (Gen.geodesic.N_SERIES (α := α) : Int) else Except.error ()).toOption.getD default) - (1 : Int)) self.a3x eps

def Gen.geodesic.Geodesic.c3f {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) (eps : α) (c : (Array α)) : (Array α) := Id.run do
  let mut c := c
  let mut mult := (1.0 : α)
  let mut o := (0 : Int)
  for l in Rs.rangeI (1 : Int) (Gen.geodesic.N_SERIES (α := α) : Int) do
    let m := ((Gen.geodesic.N_SERIES (α := α) : Int) - l) - (1 : Int)
    mult := mult * eps
    let degree : Int := (if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD default
    c := Rs.setIdx c l (mult * ((Gen.geodesic.polyvalx (α := α)) degree (Rs.slice self.c3x o (Int.ofNat self.c3x.size)) eps))
    o := o + (m + (1 : Int))
  return c

def Gen.geodesic.Geodesic.c4f {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) (eps : α) (c : (Array α)) : (Array α) := Id.run do
  let mut c := c
  let mut mult := (1.0 : α)
  let mut o := (0 : Int)
  for l in Rs.rangeI (0 : Int) (Gen.geodesic.N_SERIES (α := α) : Int) do
    let m := ((Gen.geodesic.N_SERIES (α := α) : Int) - l) - (1 : Int)
    c := Rs.setIdx c l (mult * ((Gen.geodesic.polyvalx (α := α)) ((if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD default) (Rs.slice self.c4x o (Int.ofNat self.c4x.size)) eps))
    o := o + (m + (1 : Int))
    mult := mult * eps
  return c

def Gen.geodesic.NC {α : Type} [Num α] : Int :=
  (Gen.geodesic.N_SERIES (α := α) : Int) + (1 : Int)

def Gen.geodesic.sq {α : Type} [Num α] (x : α) : α :=
  x * x

def Gen.geodesic.a1m1f {α : Type} [Num α] (eps : α) : α :=
  (let COEFF : (Array α) := #[(1.0 : α), (4.0 : α), (64.0 : α), (0.0 : α), (256.0 : α)]; let m := Int.tdiv (Gen.geodesic.N_SERIES (α := α) : Int) (2 : Int); let t := ((Gen.geodesic.polyvalx (α := α)) ((if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD default) COEFF ((Gen.geodesic.sq (α := α)) eps)) / (Rs.idx COEFF (m + (1 : Int))); (t + eps) / ((1.0 : α) - eps))

def Gen.geodesic.a2m1f {α : Type} [Num α] (eps : α) : α :=
  (let COEFF : (Array α) := #[(-11.0 : α), (-28.0 : α), (-192.0 : α), (0.0 : α), (256.0 : α)]; let m := Int.tdiv (Gen.geodesic.N_SERIES (α := α) : Int) (2 : Int); let t := ((Gen.geodesic.polyvalx (α := α)) ((if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD default) COEFF ((Gen.geodesic.sq (α := α)) eps)) / (Rs.idx COEFF (m + (1 : Int))); (t - eps) / ((1.0 : α) + eps))

def Gen.geodesic.ang_round {α : Type} [Num α] (x : α) : α := Id.run do
  let z := (1.0 : α) / (16.0 : α)
  let mut y := Num.abs x
  let w := z - y
  y := if w > (0.0 : α) then (z - w) else y
  return Num.copysign y x

def Gen.geodesic.fourier {α : Type} [Num α] (eps : α) (coeff : (Array α)) (c : (Array α)) : (Array α) := Id.run do
  let mut c := c
  let eps2 := (Gen.geodesic.sq (α := α)) eps
  let mut d := eps
  let mut o := (0 : Int)
  for l in Rs.rangeI (1 : Int) ((Gen.geodesic.N_SERIES (α := α) : Int) + 1) do
    let m := Int.tdiv ((Gen.geodesic.N_SERIES (α := α) : Int) - l) (2 : Int)
    let degree : Int := (if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD default
    c := Rs.setIdx c l ((d * ((Gen.geodesic.polyvalx (α := α)) degree (Rs.slice coeff o (Int.ofNat coeff.size)) eps2)) / (Rs.idx coeff ((o + m) + (1 : Int))))
    o := o + (m + (2 : Int))
    d := d * eps
  return c

def Gen.geodesic.c1f {α : Type} [Num α] (eps : α) (c : (Array α)) : (Array α) := Id.run do
  let mut c := c
  let COEFF : (Array α) := #[(-1.0 : α), (6.0 : α), (-16.0 : α), (32.0 : α), (-9.0 : α), (64.0 : α),
    (-128.0 : α), (2048.0 : α), (9.0 : α), (-16.0 : α), (768.0 : α), (3.0 : α),
    (-5.0 : α), (512.0 : α), (-7.0 : α), (1280.0 : α), (-7.0 : α), (2048.0 : α)]
  let t'2 := Gen.geodesic.fourier (α := α) eps COEFF c
  c := t'2
  return c

def Gen.geodesic.c1pf {α : Type} [Num α] (eps : α) (c : (Array α)) : (Array α) := Id.run do
  let mut c := c
  let COEFF : (Array α) := #[(205.0 : α), (-432.0 : α), (768.0 : α), (1536.0 : α), (4005.0 : α), (-4736.0 : α),
    (3840.0 : α), (12288.0 : α), (-225.0 : α), (116.0 : α), (384.0 : α), (-7173.0 : α),
    (2695.0 : α), (7680.0 : α), (3467.0 : α), (7680.0 : α), (38081.0 : α), (61440.0 : α)]
  let t'2 := Gen.geodesic.fourier (α := α) eps COEFF c
  c := t'2
  return c

def Gen.geodesic.c2f {α : Type} [Num α] (eps : α) (c : (Array α)) : (Array α) := Id.run do
  let mut c := c
  let COEFF : (Array α) := #[(1.0 : α), (2.0 : α), (16.0 : α), (32.0 : α), (35.0 : α), (64.0 : α),
    (384.0 : α), (2048.0 : α), (15.0 : α), (80.0 : α), (768.0 : α), (7.0 : α),
    (35.0 : α), (512.0 : α), (63.0 : α), (1280.0 : α), (77.0 : α), (2048.0 : α)]
  let t'2 := Gen.geodesic.fourier (α := α) eps COEFF c
  c := t'2
  return c

def Gen.geodesic.cos_series {α : Type} [Num α] (sinx : α) (cosx : α) (c : (Array α)) (n : Int) : α := Id.run do
  let mut index := n
  let ar := ((2.0 : α) * (cosx - sinx)) * (cosx + sinx)
  let mut t'1 : α := default
  if (Rs.bitAnd n (1 : Int)) = (1 : Int) then
    index := index - (1 : Int)
    t'1 := Rs.idx c index
  else
    t'1 := (0.0 : α)
  let mut y0 := t'1
  let mut y1 := (0.0 : α)
  for _ in Rs.rangeI (0 : Int) (Int.tdiv n (2 : Int)) do
    index := index - (1 : Int)
    y1 := ((ar * y0) - y1) + (Rs.idx c index)
    index := index - (1 : Int)
    y0 := ((ar * y1) - y0) + (Rs.idx c index)
  return cosx * (y0 - y1)

def Gen.geodesic.QD {α : Type} [Num α] : α :=
  (90.0 : α)

def Gen.geodesic.lat_fix {α : Type} [Num α] (x : α) : α :=
  if (Num.abs x) > (Gen.geodesic.QD (α := α) : α) then (Num.nan : α) else x

def Gen.geodesic.norm2 {α : Type} [Num α] (sinx : α) (cosx : α) : (α × α) := Id.run do
  let mut sinx := sinx
  let mut cosx := cosx
  let r := Num.hypot sinx cosx
  sinx := sinx / r
  cosx := cosx / r
  return (sinx, cosx)

def Gen.geodesic.sin_series {α : Type} [Num α] (sinx : α) (cosx : α) (c : (Array α)) (n : Int) : α := Id.run do
  let mut index := n + (1 : Int)
  let ar := ((2.0 : α) * (cosx - sinx)) * (cosx + sinx)
  let mut t'1 : α := default
  if (Rs.bitAnd n (1 : Int)) = (1 : Int) then
    index := index - (1 : Int)
    t'1 := Rs.idx c index
  else
    t'1 := (0.0 : α)
  let mut y0 := t'1
  let mut y1 := (0.0 : α)
  for _ in Rs.rangeI (0 : Int) (Int.tdiv n (2 : Int)) do
    index := index - (1 : Int)
    y1 := ((ar * y0) - y1) + (Rs.idx c index)
    index := index - (1 : Int)
    y0 := ((ar * y1) - y0) + (Rs.idx c index)
  return (((2.0 : α) * sinx) * cosx) * y0

def Gen.geodesic.TD {α : Type} [Num α] : α :=
  (360.0 : α)

def Gen.geodesic.remquo_quarter {α : Type} [Num α] (x : α) : (α × Int) := Id.run do
  let r2 := Num.rem x (Gen.geodesic.TD (α := α) : α)
  let a := Num.abs r2
  let mut n2 := (0 : Int)
  for k in Rs.rangeI (0 : Int) (4 : Int) do
    let boundary := ((Gen.geodesic.QD (α := α) : α) / (2.0 : α)) + ((Gen.geodesic.QD (α := α) : α) * (Num.ofInt k : α))
    if (a > boundary) ∨ ((Num.eq a boundary) ∧ ((Int.tmod k (2 : Int)) = (1 : Int))) then
      n2 := k + (1 : Int)
  let r := r2 - (Num.copysign ((Gen.geodesic.QD (α := α) : α) * (Num.ofInt n2 : α)) r2)
  let r'1 := if Num.eq r (0.0 : α) then (Num.copysign (0.0 : α) x) else r
  let low := if (Num.isSignNegative r2) = true then (Int.tmod ((4 : Int) - (Int.tmod n2 (4 : Int))) (4 : Int)) else (Int.tmod n2 (4 : Int))
  return (r'1, low)

def Gen.geodesic.HD {α : Type} [Num α] : α :=
  (180.0 : α)

def Gen.geodesic.DEGREE {α : Type} [Num α] : α :=
  (Num.pi : α) / (Gen.geodesic.HD (α := α) : α)

def Gen.geodesic.sincos_quadrant {α : Type} [Num α] (r : α) (q : Int) (x : α) : (α × α) := Id.run do
  let r'1 := r * (Gen.geodesic.DEGREE (α := α) : α)
  let (s, c) := (Num.sin r'1, Num.cos r'1)
  let (sinx, cosx) := match Rs.bitAnd q (3 : Int) with | 0 => (s, c) | 1 => (c, -s) | 2 => (-s, -c) | _ => (-c, s)
  let mut sinx := sinx
  let mut cosx := cosx
  cosx := cosx + (0.0 : α)
  if Num.eq sinx (0.0 : α) then
    sinx := Num.copysign sinx x
  return (sinx, cosx)

def Gen.geodesic.sincosdx {α : Type} [Num α] (x : α) : (α × α) :=
  (let (r, q) := (Gen.geodesic.remquo_quarter (α := α)) x; (Gen.geodesic.sincos_quadrant (α := α)) r q x)

def Gen.geodesic.tiny {α : Type} [Num α] : α :=
  Num.sqrt (2.2250738585072014e-308 : α)

def Gen.geodesic.GeodesicLine.start {α : Type} [Num α] (g : (Gen.geodesic.Geodesic α)) (lat1 : α) (lon1 : α) (p'3 : (α × α × α)) (caps : Int) : (Gen.geodesic.GeodesicLine α) := Id.run do
  let (azi1, salp1, calp1) := p'3
  let caps'1 := Rs.bitOr (Rs.bitOr (Rs.bitOr (if caps ≠ (0 : Int) then caps else (Rs.bitOr (Gen.geodesic.GEOD_DISTANCE_IN (α := α) : Int) (Gen.geodesic.GEOD_LONGITUDE (α := α) : Int))) (Gen.geodesic.GEOD_LATITUDE (α := α) : Int)) (Gen.geodesic.GEOD_AZIMUTH (α := α) : Int)) (Gen.geodesic.GEOD_LONG_UNROLL (α := α) : Int)
  let lat1'2 := (Gen.geodesic.lat_fix (α := α)) lat1
  let (sbet1, cbet1) := (Gen.geodesic.sincosdx (α := α)) ((Gen.geodesic.ang_round (α := α)) lat1'2)
  let mut sbet1 := sbet1
  let mut cbet1 := cbet1
  sbet1 := sbet1 * g.f1
  let (t'4, t'5) := Gen.geodesic.norm2 (α := α) sbet1 cbet1
  sbet1 := t'4
  cbet1 := t'5
  cbet1 := Num.max (Gen.geodesic.tiny (α := α)) cbet1
  let dn1 := Num.sqrt ((1.0 : α) + (g.ep2 * ((Gen.geodesic.sq (α := α)) sbet1)))
  let salp0 := salp1 * cbet1
  let calp0 := Num.hypot calp1 (salp1 * sbet1)
  let mut ssig1 := sbet1
  let somg1 := salp0 * sbet1
  let mut csig1 := if (¬ Num.eq sbet1 (0.0 : α)) ∨ (¬ Num.eq calp1 (0.0 : α)) then (cbet1 * calp1) else (1.0 : α)
  let comg1 := csig1
  let (t'7, t'8) := Gen.geodesic.norm2 (α := α) ssig1 csig1
  ssig1 := t'7
  csig1 := t'8
  let k2 := ((Gen.geodesic.sq (α := α)) calp0) * g.ep2
  let eps := k2 / (((2.0 : α) * ((1.0 : α) + (Num.sqrt ((1.0 : α) + k2)))) + k2)
  let mut line := ({ lat1 := lat1'2, lon1 := lon1, azi1 := azi1, salp1 := salp1, calp1 := calp1, a := g.a, b := g.b, c2 := g.c2, f := g.f, f1 := g.f1, salp0 := salp0, calp0 := calp0, k2 := k2, ssig1 := ssig1, csig1 := csig1, dn1 := dn1, stau1 := (0.0 : α), ctau1 := (0.0 : α), somg1 := somg1, comg1 := comg1, a1m1 := (0.0 : α), a2m1 := (0.0 : α), a3c := (0.0 : α), b11 := (0.0 : α), b21 := (0.0 : α), b31 := (0.0 : α), c1a := Array.replicate (Int.toNat (Gen.geodesic.NC (α := α) : Int)) (0.0 : α), c1pa := Array.replicate (Int.toNat (Gen.geodesic.NC (α := α) : Int)) (0.0 : α), c2a := Array.replicate (Int.toNat (Gen.geodesic.NC (α := α) : Int)) (0.0 : α), c3a := Array.replicate (Int.toNat (Gen.geodesic.N_SERIES (α := α) : Int)) (0.0 : α), a4 := (0.0 : α), b41 := (0.0 : α), c4a := Array.replicate (Int.toNat (Gen.geodesic.N_SERIES (α := α) : Int)) (0.0 : α), a13 := (Num.nan : α), s13 := (Num.nan : α), caps := caps'1 } : (Gen.geodesic.GeodesicLine α))
  if (Rs.bitAnd caps'1 (Gen.geodesic.CAP_C1 (α := α) : Int)) ≠ (0 : Int) then
    line := ({ line with a1m1 := (Gen.geodesic.a1m1f (α := α)) eps } : (Gen.geodesic.GeodesicLine α))
    let t'10 := Gen.geodesic.c1f (α := α) eps line.c1a
    line := ({ line with c1a := t'10 } : (Gen.geodesic.GeodesicLine α))
    line := ({ line with b11 := (Gen.geodesic.sin_series (α := α)) line.ssig1 line.csig1 line.c1a (Gen.geodesic.N_SERIES (α := α) : Int) } : (Gen.geodesic.GeodesicLine α))
    let s := Num.sin line.b11
    let c := Num.cos line.b11
    line := ({ line with stau1 := (line.ssig1 * c) + (line.csig1 * s) } : (Gen.geodesic.GeodesicLine α))
    line := ({ line with ctau1 := (line.csig1 * c) - (line.ssig1 * s) } : (Gen.geodesic.GeodesicLine α))
  if (Rs.bitAnd caps'1 (Gen.geodesic.CAP_C1P (α := α) : Int)) ≠ (0 : Int) then
    let t'12 := Gen.geodesic.c1pf (α := α) eps line.c1pa
    line := ({ line with c1pa := t'12 } : (Gen.geodesic.GeodesicLine α))
  if (Rs.bitAnd caps'1 (Gen.geodesic.CAP_C2 (α := α) : Int)) ≠ (0 : Int) then
    line := ({ line with a2m1 := (Gen.geodesic.a2m1f (α := α)) eps } : (Gen.geodesic.GeodesicLine α))
    let t'14 := Gen.geodesic.c2f (α := α) eps line.c2a
    line := ({ line with c2a := t'14 } : (Gen.geodesic.GeodesicLine α))
    line := ({ line with b21 := (Gen.geodesic.sin_series (α := α)) line.ssig1 line.csig1 line.c2a (Gen.geodesic.N_SERIES (α := α) : Int) } : (Gen.geodesic.GeodesicLine α))
  if (Rs.bitAnd caps'1 (Gen.geodesic.CAP_C3 (α := α) : Int)) ≠ (0 : Int) then
    let t'16 := Gen.geodesic.Geodesic.c3f (α := α) g eps line.c3a
    line := ({ line with c3a := t'16 } : (Gen.geodesic.GeodesicLine α))
    line := ({ line with a3c := ((-line.f) * line.salp0) * (Gen.geodesic.Geodesic.a3f (α := α) g eps) } : (Gen.geodesic.GeodesicLine α))
    line := ({ line with b31 := (Gen.geodesic.sin_series (α := α)) line.ssig1 line.csig1 line.c3a ((Gen.geodesic.N_SERIES (α := α) : Int) - (1 : Int)) } : (Gen.geodesic.GeodesicLine α))
  if (Rs.bitAnd caps'1 (Gen.geodesic.CAP_C4 (α := α) : Int)) ≠ (0 : Int) then
    let t'18 := Gen.geodesic.Geodesic.c4f (α := α) g eps line.c4a
    line := ({ line with c4a := t'18 } : (Gen.geodesic.GeodesicLine α))
    line := ({ line with a4 := ((((Gen.geodesic.sq (α := α)) line.a) * line.calp0) * line.salp0) * g.e2 } : (Gen.geodesic.GeodesicLine α))
    line := ({ line with b41 := (Gen.geodesic.cos_series (α := α)) line.ssig1 line.csig1 line.c4a (Gen.geodesic.N_SERIES (α := α) : Int) } : (Gen.geodesic.GeodesicLine α))
  return line

def Gen.geodesic.remainder_turn {α : Type} [Num α] (x : α) : α :=
  (let r2 := Num.rem x ((2.0 : α) * (Gen.geodesic.TD (α := α) : α)); let a := Num.abs r2; let n2 := if a ≤ ((Gen.geodesic.TD (α := α) : α) / (2.0 : α)) then (0.0 : α) else (if a < (((3.0 : α) * (Gen.geodesic.TD (α := α) : α)) / (2.0 : α)) then (1.0 : α) else (2.0 : α)); let r := r2 - (Num.copysign (n2 * (Gen.geodesic.TD (α := α) : α)) r2); if Num.eq r (0.0 : α) then (Num.copysign (0.0 : α) x) else r)

def Gen.geodesic.ang_normalize {α : Type} [Num α] (x : α) : α :=
  (let y := (Gen.geodesic.remainder_turn (α := α)) x; if Num.eq (Num.abs y) (Gen.geodesic.HD (α := α) : α) then (Num.copysign (Gen.geodesic.HD (α := α) : α) x) else y)

def Gen.geodesic.GeodesicLine.new {α : Type} [Num α] (g : (Gen.geodesic.Geodesic α)) (lat1 : α) (lon1 : α) (azi1 : α) (caps : Int) : (Gen.geodesic.GeodesicLine α) :=
  (let azi1'1 := (Gen.geodesic.ang_normalize (α := α)) azi1; let (salp1, calp1) := (Gen.geodesic.sincosdx (α := α)) ((Gen.geodesic.ang_round (α := α)) azi1'1); (Gen.geodesic.GeodesicLine.start (α := α)) g lat1 lon1 (azi1'1, salp1, calp1) caps)

def Gen.geodesic.GeodesicLine.plain {α : Type} [Num α] (earth : (Gen.geodesic.Geodesic α)) (lat1 : α) (lon1 : α) (azimuth : α) : (Gen.geodesic.GeodesicLine α) :=
  (Gen.geodesic.GeodesicLine.new (α := α)) earth lat1 lon1 azimuth (0 : Int)

def Gen.geodesic.Geodesic.a3_coefficients {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) : (Gen.geodesic.Geodesic α) := Id.run do
  let mut self := self
  let COEFF : (Array α) := #[(-3.0 : α), (128.0 : α), (-2.0 : α), (-3.0 : α), (64.0 : α), (-1.0 : α),
    (-3.0 : α), (-1.0 : α), (16.0 : α), (3.0 : α), (-1.0 : α), (-2.0 : α),
    (8.0 : α), (1.0 : α), (-1.0 : α), (2.0 : α), (1.0 : α), (1.0 : α)]
  let mut o := (0 : Int)
  for (k, j) in (Rs.rangeI (0 : Int) (Gen.geodesic.N_SERIES (α := α) : Int)).reverse.mapIdx fun k x => ((k : Int), x) do
    let m := if (((Gen.geodesic.N_SERIES (α := α) : Int) - j) - (1 : Int)) < j then (((Gen.geodesic.N_SERIES (α := α) : Int) - j) - (1 : Int)) else j
    let degree : Int := (if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD default
    self := ({ self with a3x := Rs.setIdx self.a3x k (((Gen.geodesic.polyvalx (α := α)) degree (Rs.slice COEFF o (Int.ofNat COEFF.size)) self.n) / (Rs.idx COEFF ((o + m) + (1 : Int)))) } : (Gen.geodesic.Geodesic α))
    o := o + (m + (2 : Int))
  return self

def Gen.geodesic.Geodesic.c3_coefficients {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) : (Gen.geodesic.Geodesic α) := Id.run do
  let mut self := self
  let COEFF : (Array α) := #[(3.0 : α), (128.0 : α), (2.0 : α), (5.0 : α), (128.0 : α), (-1.0 : α),
    (3.0 : α), (3.0 : α), (64.0 : α), (-1.0 : α), (0.0 : α), (1.0 : α),
    (8.0 : α), (-1.0 : α), (1.0 : α), (4.0 : α), (5.0 : α), (256.0 : α),
    (1.0 : α), (3.0 : α), (128.0 : α), (-3.0 : α), (-2.0 : α), (3.0 : α),
    (64.0 : α), (1.0 : α), (-3.0 : α), (2.0 : α), (32.0 : α), (7.0 : α),
    (512.0 : α), (-10.0 : α), (9.0 : α), (384.0 : α), (5.0 : α), (-9.0 : α),
    (5.0 : α), (192.0 : α), (7.0 : α), (512.0 : α), (-14.0 : α), (7.0 : α),
    (512.0 : α), (21.0 : α), (2560.0 : α)]
  let mut o := (0 : Int)
  let mut k := (0 : Int)
  for l in Rs.rangeI (1 : Int) (Gen.geodesic.N_SERIES (α := α) : Int) do
    for j in (Rs.rangeI l (Gen.geodesic.N_SERIES (α := α) : Int)).reverse do
      let m := if (((Gen.geodesic.N_SERIES (α := α) : Int) - j) - (1 : Int)) < j then (((Gen.geodesic.N_SERIES (α := α) : Int) - j) - (1 : Int)) else j
      let degree : Int := (if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD default
      self := ({ self with c3x := Rs.setIdx self.c3x k (((Gen.geodesic.polyvalx (α := α)) degree (Rs.slice COEFF o (Int.ofNat COEFF.size)) self.n) / (Rs.idx COEFF ((o + m) + (1 : Int)))) } : (Gen.geodesic.Geodesic α))
      k := k + (1 : Int)
      o := o + (m + (2 : Int))
  return self

def Gen.geodesic.Geodesic.c4_coefficients {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) : (Gen.geodesic.Geodesic α) := Id.run do
  let mut self := self
  let COEFF : (Array α) := #[(97.0 : α), (15015.0 : α), (1088.0 : α), (156.0 : α), (45045.0 : α), (-224.0 : α),
    (-4784.0 : α), (1573.0 : α), (45045.0 : α), (-10656.0 : α), (14144.0 : α), (-4576.0 : α),
    (-858.0 : α), (45045.0 : α), (64.0 : α), (624.0 : α), (-4576.0 : α), (6864.0 : α),
    (-3003.0 : α), (15015.0 : α), (100.0 : α), (208.0 : α), (572.0 : α), (3432.0 : α),
    (-12012.0 : α), (30030.0 : α), (45045.0 : α), (1.0 : α), (9009.0 : α), (-2944.0 : α),
    (468.0 : α), (135135.0 : α), (5792.0 : α), (1040.0 : α), (-1287.0 : α), (135135.0 : α),
    (5952.0 : α), (-11648.0 : α), (9152.0 : α), (-2574.0 : α), (135135.0 : α), (-64.0 : α),
    (-624.0 : α), (4576.0 : α), (-6864.0 : α), (3003.0 : α), (135135.0 : α), (8.0 : α),
    (10725.0 : α), (1856.0 : α), (-936.0 : α), (225225.0 : α), (-8448.0 : α), (4992.0 : α),
    (-1144.0 : α), (225225.0 : α), (-1440.0 : α), (4160.0 : α), (-4576.0 : α), (1716.0 : α),
    (225225.0 : α), (-136.0 : α), (63063.0 : α), (1024.0 : α), (-208.0 : α), (105105.0 : α),
    (3584.0 : α), (-3328.0 : α), (1144.0 : α), (315315.0 : α), (-128.0 : α), (135135.0 : α),
    (-2560.0 : α), (832.0 : α), (405405.0 : α), (128.0 : α), (99099.0 : α)]
  let mut o := (0 : Int)
  let mut k := (0 : Int)
  for l in Rs.rangeI (0 : Int) (Gen.geodesic.N_SERIES (α := α) : Int) do
    for j in (Rs.rangeI l (Gen.geodesic.N_SERIES (α := α) : Int)).reverse do
      let m := ((Gen.geodesic.N_SERIES (α := α) : Int) - j) - (1 : Int)
      let degree : Int := (if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD default
      self := ({ self with c4x := Rs.setIdx self.c4x k (((Gen.geodesic.polyvalx (α := α)) degree (Rs.slice COEFF o (Int.ofNat COEFF.size)) self.n) / (Rs.idx COEFF ((o + m) + (1 : Int)))) } : (Gen.geodesic.Geodesic α))
      k := k + (1 : Int)
      o := o + (m + (2 : Int))
  return self

def Gen.geodesic.NC3X {α : Type} [Num α] : Int :=
  Int.tdiv ((Gen.geodesic.N_SERIES (α := α) : Int) * ((Gen.geodesic.N_SERIES (α := α) : Int) - (1 : Int))) (2 : Int)

def Gen.geodesic.NC4X {α : Type} [Num α] : Int :=
  Int.tdiv ((Gen.geodesic.N_SERIES (α := α) : Int) * ((Gen.geodesic.N_SERIES (α := α) : Int) + (1 : Int))) (2 : Int)

def Gen.geodesic.TOL0 {α : Type} [Num α] : α :=
  (Num.epsilon : α)

def Gen.geodesic.tol2 {α : Type} [Num α] : α :=
  Num.sqrt (Gen.geodesic.TOL0 (α := α) : α)

def Gen.geodesic.Geodesic.new {α : Type} [Num α] (a : α) (f : α) : (Gen.geodesic.Geodesic α) := Id.run do
  let f1 := (1.0 : α) - f
  let e2 := f * ((2.0 : α) - f)
  let ep2 := e2 / ((Gen.geodesic.sq (α := α)) f1)
  let n := f / ((2.0 : α) - f)
  let b := a * f1
  let etol2 := ((0.1 : α) * (Gen.geodesic.tol2 (α := α))) / (Num.sqrt (((Num.max (0.001 : α) (Num.abs f)) * (Num.min (1.0 : α) ((1.0 : α) - (f / (2.0 : α))))) / (2.0 : α)))
  let c2 := (((Gen.geodesic.sq (α := α)) a) + (((Gen.geodesic.sq (α := α)) b) * (if Num.eq e2 (0.0 : α) then (1.0 : α) else ((if e2 > (0.0 : α) then (Num.atanh (Num.sqrt e2)) else (Num.atan (Num.sqrt (-e2)))) / (Num.sqrt (Num.abs e2)))))) / (2.0 : α)
  let mut g := ({ a := a, f := f, f1 := f1, ep2 := ep2, n := n, b := b, e2 := e2, c2 := c2, etol2 := etol2, a3x := Array.replicate (Int.toNat (Gen.geodesic.N_SERIES (α := α) : Int)) (0.0 : α), c3x := Array.replicate (Int.toNat (Gen.geodesic.NC3X (α := α) : Int)) (0.0 : α), c4x := Array.replicate (Int.toNat (Gen.geodesic.NC4X (α := α) : Int)) (0.0 : α) } : (Gen.geodesic.Geodesic α))
  let t'2 := Gen.geodesic.Geodesic.a3_coefficients (α := α) g
  g := t'2
  let t'4 := Gen.geodesic.Geodesic.c3_coefficients (α := α) g
  g := t'4
  let t'6 := Gen.geodesic.Geodesic.c4_coefficients (α := α) g
  g := t'6
  return g

inductive Gen.geodesic.AreaRange where
  | Signed
  | Unsigned
deriving Inhabited, Repr, DecidableEq
def Gen.geodesic.AreaRange.toIdx : Gen.geodesic.AreaRange → Int
  | .Signed => 0
  | .Unsigned => 1

def Gen.geodesic.DEG_TO_RAD {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

def Gen.geodesic.GEOD_ARCMODE {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (0 : Int)

def Gen.geodesic.GEOD_AREA {α : Type} [Num α] : Int :=
  Rs.bitOr (Rs.shl (1 : Int) (14 : Int)) (Gen.geodesic.CAP_C4 (α := α) : Int)

def Gen.geodesic.GEOD_DISTANCE {α : Type} [Num α] : Int :=
  Rs.bitOr (Rs.shl (1 : Int) (10 : Int)) (Gen.geodesic.CAP_C1 (α := α) : Int)

def Gen.geodesic.GEOD_GEODESICSCALE {α : Type} [Num α] : Int :=
  Rs.bitOr (Rs.bitOr (Rs.shl (1 : Int) (13 : Int)) (Gen.geodesic.CAP_C1 (α := α) : Int)) (Gen.geodesic.CAP_C2 (α := α) : Int)

def Gen.geodesic.GEOD_REDUCEDLENGTH {α : Type} [Num α] : Int :=
  Rs.bitOr (Rs.bitOr (Rs.shl (1 : Int) (12 : Int)) (Gen.geodesic.CAP_C1 (α := α) : Int)) (Gen.geodesic.CAP_C2 (α := α) : Int)

def Gen.geodesic.GNOM_CAPS {α : Type} [Num α] : Int :=
  Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Gen.geodesic.GEOD_LATITUDE (α := α) : Int) (Gen.geodesic.GEOD_LONGITUDE (α := α) : Int)) (Gen.geodesic.GEOD_DISTANCE_IN (α := α) : Int)) (Gen.geodesic.GEOD_REDUCEDLENGTH (α := α) : Int)) (Gen.geodesic.GEOD_GEODESICSCALE (α := α) : Int)

def Gen.geodesic.Geodesic.ellipsoid_area {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) : α :=
  ((4.0 : α) * (Num.pi : α)) * self.c2

def Gen.geodesic.Geodesic.equatorial_radius {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) : α :=
  self.a

def Gen.geodesic.Geodesic.flattening {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) : α :=
  self.f

structure Gen.geodesic.c.GeodGeodesic (α : Type) where
  a : α
  f : α
  f1 : α
  e2 : α
  ep2 : α
  n : α
  b : α
  c2 : α
  etol2 : α
  a3x : (Array α)
  c3x : (Array α)
  c4x : (Array α)
deriving Inhabited

def Gen.geodesic.Geodesic.from_GeodGeodesic {α : Type} [Num α] (g : (Gen.geodesic.c.GeodGeodesic α)) : (Gen.geodesic.Geodesic α) :=
  ({ a := g.a, f := g.f, f1 := g.f1, ep2 := g.ep2, n := g.n, b := g.b, e2 := g.e2, c2 := g.c2, etol2 := g.etol2, a3x := g.a3x, c3x := g.c3x, c4x := g.c4x } : (Gen.geodesic.Geodesic α))

structure Gen.geodesic.Lengths (α : Type) where
  s12b : α
  m12b : α
  m0 : α
  big_m12 : α
  big_m21 : α
deriving Inhabited

structure Gen.geodesic.Sig (α : Type) where
  s : α
  c : α
  dn : α
deriving Inhabited

def Gen.geodesic.WANT_M0 {α : Type} [Num α] : Int :=
  (4 : Int)

def Gen.geodesic.WANT_M12 {α : Type} [Num α] : Int :=
  (8 : Int)

def Gen.geodesic.WANT_M12B {α : Type} [Num α] : Int :=
  (2 : Int)

def Gen.geodesic.WANT_M21 {α : Type} [Num α] : Int :=
  (16 : Int)

def Gen.geodesic.WANT_S12B {α : Type} [Num α] : Int :=
  (1 : Int)

def Gen.geodesic.Geodesic.lengths {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) (eps : α) (sig12 : α) (p1 : (Gen.geodesic.Sig α)) (p2 : (Gen.geodesic.Sig α)) (cbet : (α × α)) (want : Int) (ca : (Array α)) : ((Gen.geodesic.Lengths α) × (Array α)) := Id.run do
  let mut ca := ca
  let (ssig1, csig1, dn1) := (p1.s, p1.c, p1.dn)
  let (ssig2, csig2, dn2) := (p2.s, p2.c, p2.dn)
  let (cbet1, cbet2) := cbet
  let mut out : (Gen.geodesic.Lengths α) := (default : (Gen.geodesic.Lengths α))
  let mut m0 := (0.0 : α)
  let mut j12 := (0.0 : α)
  let mut a1 := (0.0 : α)
  let mut a2 := (0.0 : α)
  let mut cb := Array.replicate (Int.toNat (Gen.geodesic.NC (α := α) : Int)) (0.0 : α)
  let redlp := decide ((Rs.bitAnd want (Rs.bitOr (Rs.bitOr (Rs.bitOr (Gen.geodesic.WANT_M12B (α := α) : Int) (Gen.geodesic.WANT_M0 (α := α) : Int)) (Gen.geodesic.WANT_M12 (α := α) : Int)) (Gen.geodesic.WANT_M21 (α := α) : Int))) ≠ (0 : Int))
  let want_s12b := decide ((Rs.bitAnd want (Gen.geodesic.WANT_S12B (α := α) : Int)) ≠ (0 : Int))
  if (want_s12b = true) ∨ (redlp = true) then
    a1 := (Gen.geodesic.a1m1f (α := α)) eps
    let t'2 := Gen.geodesic.c1f (α := α) eps ca
    ca := t'2
    if redlp = true then
      a2 := (Gen.geodesic.a2m1f (α := α)) eps
      let t'4 := Gen.geodesic.c2f (α := α) eps cb
      cb := t'4
      m0 := a1 - a2
      a2 := (1.0 : α) + a2
    a1 := (1.0 : α) + a1
  if want_s12b = true then
    let b1 := ((Gen.geodesic.sin_series (α := α)) ssig2 csig2 ca (Gen.geodesic.N_SERIES (α := α) : Int)) - ((Gen.geodesic.sin_series (α := α)) ssig1 csig1 ca (Gen.geodesic.N_SERIES (α := α) : Int))
    out := ({ out with s12b := a1 * (sig12 + b1) } : (Gen.geodesic.Lengths α))
    if redlp = true then
      let b2 := ((Gen.geodesic.sin_series (α := α)) ssig2 csig2 cb (Gen.geodesic.N_SERIES (α := α) : Int)) - ((Gen.geodesic.sin_series (α := α)) ssig1 csig1 cb (Gen.geodesic.N_SERIES (α := α) : Int))
      j12 := (m0 * sig12) + ((a1 * b1) - (a2 * b2))
  else
    if redlp = true then
      for l in Rs.rangeI (1 : Int) ((Gen.geodesic.N_SERIES (α := α) : Int) + 1) do
        cb := Rs.setIdx cb l ((a1 * (Rs.idx ca l)) - (a2 * (Rs.idx cb l)))
      j12 := (m0 * sig12) + (((Gen.geodesic.sin_series (α := α)) ssig2 csig2 cb (Gen.geodesic.N_SERIES (α := α) : Int)) - ((Gen.geodesic.sin_series (α := α)) ssig1 csig1 cb (Gen.geodesic.N_SERIES (α := α) : Int)))
  out := ({ out with m0 := m0 } : (Gen.geodesic.Lengths α))
  if (Rs.bitAnd want (Gen.geodesic.WANT_M12B (α := α) : Int)) ≠ (0 : Int) then
    out := ({ out with m12b := ((dn2 * (csig1 * ssig2)) - (dn1 * (ssig1 * csig2))) - ((csig1 * csig2) * j12) } : (Gen.geodesic.Lengths α))
  if (Rs.bitAnd want (Rs.bitOr (Gen.geodesic.WANT_M12 (α := α) : Int) (Gen.geodesic.WANT_M21 (α := α) : Int))) ≠ (0 : Int) then
    let csig12 := (csig1 * csig2) + (ssig1 * ssig2)
    let t := ((self.ep2 * (cbet1 - cbet2)) * (cbet1 + cbet2)) / (dn1 + dn2)
    if (Rs.bitAnd want (Gen.geodesic.WANT_M12 (α := α) : Int)) ≠ (0 : Int) then
      out := ({ out with big_m12 := csig12 + ((((t * ssig2) - (csig2 * j12)) * ssig1) / dn1) } : (Gen.geodesic.Lengths α))
    if (Rs.bitAnd want (Gen.geodesic.WANT_M21 (α := α) : Int)) ≠ (0 : Int) then
      out := ({ out with big_m21 := csig12 - ((((t * ssig1) - (csig1 * j12)) * ssig2) / dn2) } : (Gen.geodesic.Lengths α))
  return (out, ca)

structure Gen.geodesic.Lambda (α : Type) where
  lam12 : α
  salp2 : α
  calp2 : α
  sig12 : α
  p1 : (Gen.geodesic.Sig α)
  p2 : (Gen.geodesic.Sig α)
  eps : α
  domg12 : α
  dlam12 : α
deriving Inhabited

inductive Gen.geodesic.Slope where
  | Compute
  | Skip
deriving Inhabited, Repr, DecidableEq
def Gen.geodesic.Slope.toIdx : Gen.geodesic.Slope → Int
  | .Compute => 0
  | .Skip => 1

def Gen.geodesic.Geodesic.lambda12 {α : Type} [Num α] (self : (Gen.geodesic.Geodesic α)) (sbet1 : α) (cbet1 : α) (dn1 : α) (sbet2 : α) (cbet2 : α) (dn2 : α) (salp1 : α) (calp1 : α) (slam120 : α) (clam120 : α) (slope : Gen.geodesic.Slope) (ca : (Array α)) : ((Gen.geodesic.Lambda α) × (Array α)) := Id.run do
  let mut ca := ca
  let mut calp1'1 := calp1
  if (Num.eq sbet1 (0.0 : α)) ∧ (Num.eq calp1'1 (0.0 : α)) then
    calp1'1 := -(Gen.geodesic.tiny (α := α))
  let salp0 := salp1 * cbet1
  let calp0 := Num.hypot calp1'1 (salp1 * sbet1)
  let mut ssig1 := sbet1
  let somg1 := salp0 * sbet1
  let mut csig1 := calp1'1 * cbet1
  let comg1 := csig1
  let (t'3, t'4) := Gen.geodesic.norm2 (α := α) ssig1 csig1
  ssig1 := t'3
  csig1 := t'4
  let salp2 := if ¬ Num.eq cbet2 cbet1 then (salp0 / cbet2) else salp1
  let calp2 := if (¬ Num.eq cbet2 cbet1) ∨ (¬ Num.eq (Num.abs sbet2) (-sbet1)) then ((Num.sqrt (((Gen.geodesic.sq (α := α)) (calp1'1 * cbet1)) + (if cbet1 < (-sbet1) then ((cbet2 - cbet1) * (cbet1 + cbet2)) else ((sbet1 - sbet2) * (sbet1 + sbet2))))) / cbet2) else (Num.abs calp1'1)
  let mut ssig2 := sbet2
  let somg2 := salp0 * sbet2
  let mut csig2 := calp2 * cbet2
  let comg2 := csig2
  let (t'6, t'7) := Gen.geodesic.norm2 (α := α) ssig2 csig2
  ssig2 := t'6
  csig2 := t'7
  let sig12 := Num.atan2 ((Num.max (0.0 : α) ((csig1 * ssig2) - (ssig1 * csig2))) + (0.0 : α)) ((csig1 * csig2) + (ssig1 * ssig2))
  let somg12 := (Num.max (0.0 : α) ((comg1 * somg2) - (somg1 * comg2))) + (0.0 : α)
  let comg12 := (comg1 * comg2) + (somg1 * somg2)
  let eta := Num.atan2 ((somg12 * clam120) - (comg12 * slam120)) ((comg12 * clam120) + (somg12 * slam120))
  let k2 := ((Gen.geodesic.sq (α := α)) calp0) * self.ep2
  let eps := k2 / (((2.0 : α) * ((1.0 : α) + (Num.sqrt ((1.0 : α) + k2)))) + k2)
  let t'9 := Gen.geodesic.Geodesic.c3f (α := α) self eps ca
  ca := t'9
  let b312 := ((Gen.geodesic.sin_series (α := α)) ssig2 csig2 ca ((Gen.geodesic.N_SERIES (α := α) : Int) - (1 : Int))) - ((Gen.geodesic.sin_series (α := α)) ssig1 csig1 ca ((Gen.geodesic.N_SERIES (α := α) : Int) - (1 : Int)))
  let domg12 := (((-self.f) * (Gen.geodesic.Geodesic.a3f (α := α) self eps)) * salp0) * (sig12 + b312)
  let lam12 := eta + domg12
  let p1 := ({ s := ssig1, c := csig1, dn := dn1 } : (Gen.geodesic.Sig α))
  let p2 := ({ s := ssig2, c := csig2, dn := dn2 } : (Gen.geodesic.Sig α))
  let mut dlam12 := (0.0 : α)
  if slope = Gen.geodesic.Slope.Compute then
    if Num.eq calp2 (0.0 : α) then
      dlam12 := (((-2.0 : α) * self.f1) * dn1) / sbet1
    else
      let (t'10, t'11) := Gen.geodesic.Geodesic.lengths (α := α) self eps sig12 p1 p2 (cbet1, cbet2) (Gen.geodesic.WANT_M12B (α := α) : Int) ca
      ca := t'11
      dlam12 := t'10.m12b
      dlam12 := dlam12 * (self.f1 / (calp2 * cbet2))
  return (({ lam12 := lam12, salp2 := salp2, calp2 := calp2, sig12 := sig12, p1 := p1, p2 := p2, eps := eps, domg12 := domg12, dlam12 := dlam12 } : (Gen.geodesic.Lambda α)), ca)

def Gen.geodesic.Geodesic.unit {α : Type} [Num α] (f : α) : (Gen.geodesic.Geodesic α) :=
  (Gen.geodesic.Geodesic.new (α := α)) (1.0 : α) f

def Gen.geodesic.Geodesic.wgs84 {α : Type} [Num α] : (Gen.geodesic.Geodesic α) :=
  (Gen.geodesic.Geodesic.new (α := α)) (6378137.0 : α) ((1.0 : α) / (298.257223563 : α))

def Gen.geodesic.GeodesicLine.arc {α : Type} [Num α] (self : (Gen.geodesic.GeodesicLine α)) : α :=
  self.a13

def Gen.geodesic.GeodesicLine.azimuth {α : Type} [Num α] (self : (Gen.geodesic.GeodesicLine α)) : α :=
  self.azi1

def Gen.geodesic.GeodesicLine.capabilities {α : Type} [Num α] (self : (Gen.geodesic.GeodesicLine α)) : Int :=
  self.caps

def Gen.geodesic.GeodesicLine.distance {α : Type} [Num α] (self : (Gen.geodesic.GeodesicLine α)) : α :=
  self.s13

structure Gen.geodesic.c.GeodGeodesicLine (α : Type) where
  lat1 : α
  lon1 : α
  azi1 : α
  a : α
  f : α
  salp1 : α
  calp1 : α
  a13 : α
  s13 : α
  b : α
  c2 : α
  f1 : α
  salp0 : α
  calp0 : α
  k2 : α
  ssig1 : α
  csig1 : α
  dn1 : α
  stau1 : α
  ctau1 : α
  somg1 : α
  comg1 : α
  a1m1 : α
  a2m1 : α
  a3c : α
  b11 : α
  b21 : α
  b31 : α
  a4 : α
  b41 : α
  c1a : (Array α)
  c1pa : (Array α)
  c2a : (Array α)
  c3a : (Array α)
  c4a : (Array α)
  caps : Int
deriving Inhabited

def Gen.geodesic.GeodesicLine.from_GeodGeodesicLine {α : Type} [Num α] (l : (Gen.geodesic.c.GeodGeodesicLine α)) : (Gen.geodesic.GeodesicLine α) :=
  ({ lat1 := l.lat1, lon1 := l.lon1, azi1 := l.azi1, salp1 := l.salp1, calp1 := l.calp1, a := l.a, b := l.b, c2 := l.c2, f := l.f, f1 := l.f1, salp0 := l.salp0, calp0 := l.calp0, k2 := l.k2, ssig1 := l.ssig1, csig1 := l.csig1, dn1 := l.dn1, stau1 := l.stau1, ctau1 := l.ctau1, somg1 := l.somg1, comg1 := l.comg1, a1m1 := l.a1m1, a2m1 := l.a2m1, a3c := l.a3c, b11 := l.b11, b21 := l.b21, b31 := l.b31, c1a := l.c1a, c1pa := l.c1pa, c2a := l.c2a, c3a := l.c3a, a4 := l.a4, b41 := l.b41, c4a := l.c4a, a13 := l.a13, s13 := l.s13, caps := l.caps } : (Gen.geodesic.GeodesicLine α))

def Gen.geodesic.GeodesicLine.from_azimuth {α : Type} [Num α] (earth : (Gen.geodesic.Geodesic α)) (lat1 : α) (lon1 : α) (azimuth : α) : (Gen.geodesic.GeodesicLine α) :=
  (Gen.geodesic.GeodesicLine.new (α := α)) earth lat1 lon1 azimuth (Gen.geodesic.GNOM_CAPS (α := α) : Int)

def Gen.geodesic.GeodesicLine.from_start {α : Type} [Num α] (g : (Gen.geodesic.Geodesic α)) (lat1 : α) (lon1 : α) (azi1 : α) (caps : Int) : (Gen.geodesic.GeodesicLine α) :=
  (Gen.geodesic.GeodesicLine.new (α := α)) g lat1 lon1 azi1 caps

def Gen.geodesic.GeodesicLine.latitude {α : Type} [Num α] (self : (Gen.geodesic.GeodesicLine α)) : α :=
  self.lat1

def Gen.geodesic.GeodesicLine.longitude {α : Type} [Num α] (self : (Gen.geodesic.GeodesicLine α)) : α :=
  self.lon1

structure Gen.geodesic.Inverse (α : Type) where
  salp1 : α
  calp1 : α
  salp2 : α
  calp2 : α
  s12 : α
  m12 : α
  big_m12 : α
  big_m21 : α
  big_s12 : α
  a12 : α
deriving Inhabited

structure Gen.geodesic.InverseSolution (α : Type) where
  a12 : α
  s12 : α
  azi1 : α
  azi2 : α
  m12 : α
  big_m12 : α
  big_m21 : α
  big_s12 : α
deriving Inhabited

def Gen.geodesic.InverseSolution.beq {α : Type} [Num α] (a b : (Gen.geodesic.InverseSolution α)) : Bool :=
  (decide (Num.eq a.a12 b.a12)) && (decide (Num.eq a.s12 b.s12)) && (decide (Num.eq a.azi1 b.azi1)) && (decide (Num.eq a.azi2 b.azi2)) && (decide (Num.eq a.m12 b.m12)) && (decide (Num.eq a.big_m12 b.big_m12)) && (decide (Num.eq a.big_m21 b.big_m21)) && (decide (Num.eq a.big_s12 b.big_s12))

def Gen.geodesic.MAXIT1 {α : Type} [Num α] : Int :=
  (20 : Int)

def Gen.geodesic.MAXIT2 {α : Type} [Num α] : Int :=
  ((Gen.geodesic.MAXIT1 (α := α) : Int) + (53 : Int)) + (10 : Int)

def Gen.geodesic.OUT_ALL {α : Type} [Num α] : Int :=
  (32640 : Int)

inductive Gen.geodesic.Orientation where
  | CounterClockwise
  | Clockwise
deriving Inhabited, Repr, DecidableEq
def Gen.geodesic.Orientation.toIdx : Gen.geodesic.Orientation → Int
  | .CounterClockwise => 0
  | .Clockwise => 1

structure Gen.geodesic.Polygon (α : Type) where
  polyline : Bool
  lat0 : α
  lon0 : α
  lat : α
  lon : α
  perimeter : (Array α)
  area : (Array α)
  num : Int
  crossings : Int
deriving Inhabited

inductive Gen.geodesic.PolygonKind where
  | Polygon
  | Polyline
deriving Inhabited, Repr, DecidableEq
def Gen.geodesic.PolygonKind.toIdx : Gen.geodesic.PolygonKind → Int
  | .Polygon => 0
  | .Polyline => 1

def Gen.geodesic.Polygon.new {α : Type} [Num α] (kind : Gen.geodesic.PolygonKind) : (Gen.geodesic.Polygon α) :=
  ({ polyline := decide (kind = Gen.geodesic.PolygonKind.Polyline), lat0 := (Num.nan : α), lon0 := (Num.nan : α), lat := (Num.nan : α), lon := (Num.nan : α), perimeter := Array.replicate (Int.toNat (2 : Int)) (0.0 : α), area := Array.replicate (Int.toNat (2 : Int)) (0.0 : α), num := (0 : Int), crossings := (0 : Int) } : (Gen.geodesic.Polygon α))

def Gen.geodesic.Polygon.clear {α : Type} [Num α] (self : (Gen.geodesic.Polygon α)) : (Gen.geodesic.Polygon α) := Id.run do
  let mut self := self
  let kind := if self.polyline = true then Gen.geodesic.PolygonKind.Polyline else Gen.geodesic.PolygonKind.Polygon
  self := (Gen.geodesic.Polygon.new (α := α)) kind
  return self

structure Gen.geodesic.c.GeodPolygon (α : Type) where
  lat : α
  lon : α
  lat0 : α
  lon0 : α
  area : (Array α)
  perimeter : (Array α)
  polyline : Int
  crossings : Int
  num : Int
deriving Inhabited

def Gen.geodesic.Polygon.from_GeodPolygon {α : Type} [Num α] (p : (Gen.geodesic.c.GeodPolygon α)) : (Gen.geodesic.Polygon α) :=
  ({ polyline := decide (p.polyline ≠ (0 : Int)), lat0 := p.lat0, lon0 := p.lon0, lat := p.lat, lon := p.lon, perimeter := p.perimeter, area := p.area, num := p.num, crossings := p.crossings } : (Gen.geodesic.Polygon α))

structure Gen.geodesic.PolygonTotals (α : Type) where
  num : Int
  area : (Option α)
  perimeter : α
deriving Inhabited

def Gen.geodesic.PolygonTotals.beq {α : Type} [Num α] (a b : (Gen.geodesic.PolygonTotals α)) : Bool :=
  (decide (a.num = b.num)) && (match a.area, b.area with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (decide (Num.eq a.perimeter b.perimeter))

structure Gen.geodesic.Position (α : Type) where
  computed : Int
  lat2 : α
  lon2 : α
  azi2 : α
  s12 : α
  m12 : α
  big_m12 : α
  big_m21 : α
  big_s12 : α
  a12 : α
deriving Inhabited

def Gen.geodesic.Position.beq {α : Type} [Num α] (a b : (Gen.geodesic.Position α)) : Bool :=
  (decide (a.computed = b.computed)) && (decide (Num.eq a.lat2 b.lat2)) && (decide (Num.eq a.lon2 b.lon2)) && (decide (Num.eq a.azi2 b.azi2)) && (decide (Num.eq a.s12 b.s12)) && (decide (Num.eq a.m12 b.m12)) && (decide (Num.eq a.big_m12 b.big_m12)) && (decide (Num.eq a.big_m21 b.big_m21)) && (decide (Num.eq a.big_s12 b.big_s12)) && (decide (Num.eq a.a12 b.a12))

structure Gen.geodesic.Start (α : Type) where
  sig12 : α
  salp1 : α
  calp1 : α
  salp2 : α
  calp2 : α
  dnm : α
deriving Inhabited

def Gen.geodesic.TOLB {α : Type} [Num α] : α :=
  (Gen.geodesic.TOL0 (α := α) : α)

def Gen.geodesic.sumx {α : Type} [Num α] (u : α) (v : α) : (α × α) := Id.run do
  let s := u + v
  let mut up := s - v
  let mut vpp := s - up
  up := up - u
  vpp := vpp - v
  let t := if ¬ Num.eq s (0.0 : α) then ((0.0 : α) - (up + vpp)) else s
  return (s, t)

def Gen.geodesic.acc_add {α : Type} [Num α] (s : (Array α)) (y : α) : (Array α) := Id.run do
  let mut s := s
  let (z, u) := (Gen.geodesic.sumx (α := α)) y (Rs.idx s (1 : Int))
  let (s0, s1) := (Gen.geodesic.sumx (α := α)) z (Rs.idx s (0 : Int))
  s := Rs.setIdx s (0 : Int) s0
  s := Rs.setIdx s (1 : Int) s1
  if Num.eq (Rs.idx s (0 : Int)) (0.0 : α) then
    s := Rs.setIdx s (0 : Int) u
  else
    s := Rs.setIdx s (1 : Int) ((Rs.idx s (1 : Int)) + u)
  return s

def Gen.geodesic.remainder_by {α : Type} [Num α] (x : α) (y : α) : α :=
  (let r2 := Num.rem x ((2.0 : α) * y); let a := Num.abs r2; let correction := if a ≤ (y / (2.0 : α)) then (0.0 : α) else (if a < y then y else (if (a - y) < (y / (2.0 : α)) then y else ((2.0 : α) * y))); let r := r2 - (Num.copysign correction r2); if Num.eq r (0.0 : α) then (Num.copysign (0.0 : α) x) else r)

def Gen.geodesic.acc_rem {α : Type} [Num α] (s : (Array α)) (y : α) : (Array α) := Id.run do
  let mut s := s
  s := Rs.setIdx s (0 : Int) ((Gen.geodesic.remainder_by (α := α)) (Rs.idx s (0 : Int)) y)
  let t'2 := Gen.geodesic.acc_add (α := α) s (0.0 : α)
  s := t'2
  return s

def Gen.geodesic.acc_sum {α : Type} [Num α] (s : (Array α)) (y : α) : α := Id.run do
  let mut t := s
  let t'2 := Gen.geodesic.acc_add (α := α) t y
  t := t'2
  return Rs.idx t (0 : Int)

def Gen.geodesic.ang_diff {α : Type} [Num α] (x : α) (y : α) : (α × α) := Id.run do
  let (d, t) := (Gen.geodesic.sumx (α := α)) ((Gen.geodesic.remainder_turn (α := α)) (-x)) ((Gen.geodesic.remainder_turn (α := α)) y)
  let mut d := d
  let mut t := t
  (d, t) := (Gen.geodesic.sumx (α := α)) ((Gen.geodesic.remainder_turn (α := α)) d) t
  if (Num.eq d (0.0 : α)) ∨ (Num.eq (Num.abs d) (Gen.geodesic.HD (α := α) : α)) then
    d := Num.copysign d (if Num.eq t (0.0 : α) then (y - x) else (-t))
  return (d, t)

def Gen.geodesic.area_reduce {α : Type} [Num α] (area : α) (area0 : α) (crossings : Int) (orientation : Gen.geodesic.Orientation) (range : Gen.geodesic.AreaRange) : α := Id.run do
  let mut area'1 := (Gen.geodesic.remainder_by (α := α)) area area0
  if (Rs.bitAnd crossings (1 : Int)) ≠ (0 : Int) then
    area'1 := area'1 + (((if area'1 < (0.0 : α) then (1.0 : α) else (-1.0 : α)) * area0) / (2.0 : α))
  if orientation = Gen.geodesic.Orientation.CounterClockwise then
    area'1 := area'1 * (-1.0 : α)
  match range with
  | Gen.geodesic.AreaRange.Signed =>
    if area'1 > (area0 / (2.0 : α)) then
      area'1 := area'1 - area0
    else
      if area'1 ≤ ((-area0) / (2.0 : α)) then
        area'1 := area'1 + area0
  | Gen.geodesic.AreaRange.Unsigned =>
    if area'1 ≥ area0 then
      area'1 := area'1 - area0
    else
      if area'1 < (0.0 : α) then
        area'1 := area'1 + area0
  return (0.0 : α) + area'1

def Gen.geodesic.area_reduce_acc {α : Type} [Num α] (area : (Array α)) (area0 : α) (crossings : Int) (orientation : Gen.geodesic.Orientation) (range : Gen.geodesic.AreaRange) : (α × (Array α)) := Id.run do
  let mut area := area
  let t'2 := Gen.geodesic.acc_rem (α := α) area area0
  area := t'2
  if (Rs.bitAnd crossings (1 : Int)) ≠ (0 : Int) then
    let t'4 := Gen.geodesic.acc_add (α := α) area (((if (Rs.idx area (0 : Int)) < (0.0 : α) then (1.0 : α) else (-1.0 : α)) * area0) / (2.0 : α))
    area := t'4
  if orientation = Gen.geodesic.Orientation.CounterClockwise then
    area := Rs.setIdx area (0 : Int) (-(Rs.idx area (0 : Int)))
    area := Rs.setIdx area (1 : Int) (-(Rs.idx area (1 : Int)))
  match range with
  | Gen.geodesic.AreaRange.Signed =>
    if (Rs.idx area (0 : Int)) > (area0 / (2.0 : α)) then
      let t'6 := Gen.geodesic.acc_add (α := α) area (-area0)
      area := t'6
    else
      if (Rs.idx area (0 : Int)) ≤ ((-area0) / (2.0 : α)) then
        let t'8 := Gen.geodesic.acc_add (α := α) area area0
        area := t'8
  | Gen.geodesic.AreaRange.Unsigned =>
    if (Rs.idx area (0 : Int)) ≥ area0 then
      let t'10 := Gen.geodesic.acc_add (α := α) area (-area0)
      area := t'10
    else
      if (Rs.idx area (0 : Int)) < (0.0 : α) then
        let t'12 := Gen.geodesic.acc_add (α := α) area area0
        area := t'12
  return ((0.0 : α) + (Rs.idx area (0 : Int)), area)

def Gen.geodesic.astroid {α : Type} [Num α] (x : α) (y : α) : α := Id.run do
  let p := (Gen.geodesic.sq (α := α)) x
  let q := (Gen.geodesic.sq (α := α)) y
  let r := ((p + q) - (1.0 : α)) / (6.0 : α)
  if ¬ ((Num.eq q (0.0 : α)) ∧ (r ≤ (0.0 : α))) then
    let s := (p * q) / (4.0 : α)
    let r2 := (Gen.geodesic.sq (α := α)) r
    let r3 := r * r2
    let disc := s * (s + ((2.0 : α) * r3))
    let mut u := r
    if disc ≥ (0.0 : α) then
      let mut t3 := s + r3
      t3 := t3 + (if t3 < (0.0 : α) then (-(Num.sqrt disc)) else (Num.sqrt disc))
      let t := Num.cbrt t3
      u := u + (t + (if ¬ Num.eq t (0.0 : α) then (r2 / t) else (0.0 : α)))
    else
      let ang := Num.atan2 (Num.sqrt (-disc)) (-(s + r3))
      u := u + (((2.0 : α) * r) * (Num.cos (ang / (3.0 : α))))
    let v := Num.sqrt (((Gen.geodesic.sq (α := α)) u) + q)
    let uv := if u < (0.0 : α) then (q / (v - u)) else (u + v)
    let w := (uv - q) / ((2.0 : α) * v)
    return uv / ((Num.sqrt (uv + ((Gen.geodesic.sq (α := α)) w))) + w)
  else
    return (0.0 : α)

def Gen.geodesic.atan2dx {α : Type} [Num α] (y : α) (x : α) : α := Id.run do
  let (x'1, y'2) := (x, y)
  let mut x'1 := x'1
  let mut y'2 := y'2
  let mut q := (0 : Int)
  if (Num.abs y'2) > (Num.abs x'1) then
    let t'3 := x'1
    x'1 := y'2
    y'2 := t'3
    q := (2 : Int)
  if (Num.isSignNegative x'1) = true then
    x'1 := -x'1
    q := q + (1 : Int)
  let mut ang := (Num.atan2 y'2 x'1) / (Gen.geodesic.DEGREE (α := α) : α)
  match q with
  | 1 =>
    ang := (Num.copysign (Gen.geodesic.HD (α := α) : α) y'2) - ang
  | 2 =>
    ang := (Gen.geodesic.QD (α := α) : α) - ang
  | 3 =>
    ang := (-(Gen.geodesic.QD (α := α) : α)) + ang
  | _ =>
    pure ()
  return ang

def Gen.geodesic.degrees {α : Type} [Num α] (radians : α) : α :=
  radians / (Gen.geodesic.DEG_TO_RAD (α := α) : α)

def Gen.geodesic.nothing_computed {α : Type} [Num α] : (Gen.geodesic.Position α) :=
  ({ computed := (0 : Int), lat2 := (0.0 : α), lon2 := (0.0 : α), azi2 := (0.0 : α), s12 := (0.0 : α), m12 := (0.0 : α), big_m12 := (0.0 : α), big_m21 := (0.0 : α), big_s12 := (0.0 : α), a12 := (Num.nan : α) } : (Gen.geodesic.Position α))

def Gen.geodesic.radians {α : Type} [Num α] (degrees : α) : α :=
  degrees * (Gen.geodesic.DEG_TO_RAD (α := α) : α)

def Gen.geodesic.sincosde {α : Type} [Num α] (x : α) (t : α) : (α × α) :=
  (let (r, q) := (Gen.geodesic.remquo_quarter (α := α)) x; (Gen.geodesic.sincos_quadrant (α := α)) ((Gen.geodesic.ang_round (α := α)) (r + t)) q x)

def Gen.geodesic.tol1 {α : Type} [Num α] : α :=
  (200.0 : α) * (Gen.geodesic.TOL0 (α := α) : α)

def Gen.geodesic.transit {α : Type} [Num α] (lon1 : α) (lon2 : α) : Int :=
  (let lon12 := ((Gen.geodesic.ang_diff (α := α)) lon1 lon2).1; let lon1'1 := (Gen.geodesic.ang_normalize (α := α)) lon1; let lon2'2 := (Gen.geodesic.ang_normalize (α := α)) lon2; if (lon12 > (0.0 : α)) ∧ (((lon1'1 < (0.0 : α)) ∧ (lon2'2 ≥ (0.0 : α))) ∨ ((lon1'1 > (0.0 : α)) ∧ (Num.eq lon2'2 (0.0 : α)))) then (1 : Int) else (if ((lon12 < (0.0 : α)) ∧ (lon1'1 ≥ (0.0 : α))) ∧ (lon2'2 < (0.0 : α)) then (-1 : Int) else (0 : Int)))

def Gen.geodesic.transit_direct {α : Type} [Num α] (lon1 : α) (lon2 : α) : Int :=
  (let lon1'1 := (Gen.geodesic.remainder_by (α := α)) lon1 ((2.0 : α) * (Gen.geodesic.TD (α := α) : α)); let lon2'2 := (Gen.geodesic.remainder_by (α := α)) lon2 ((2.0 : α) * (Gen.geodesic.TD (α := α) : α)); (if (!((decide (lon2'2 ≥ (0.0 : α))) && (decide (lon2'2 < (Gen.geodesic.TD (α := α) : α))))) then (1 : Int) else 0) - (if (!((decide (lon1'1 ≥ (0.0 : α))) && (decide (lon1'1 < (Gen.geodesic.TD (α := α) : α))))) then (1 : Int) else 0))

def Gen.geodesic.xthresh {α : Type} [Num α] : α :=
  (1000.0 : α) * (Gen.geodesic.tol2 (α := α))

def Gen.geodesic.c.GeodGeodesic.from_Geodesic {α : Type} [Num α] (g : (Gen.geodesic.Geodesic α)) : (Gen.geodesic.c.GeodGeodesic α) :=
  ({ a := g.a, f := g.f, f1 := g.f1, e2 := g.e2, ep2 := g.ep2, n := g.n, b := g.b, c2 := g.c2, etol2 := g.etol2, a3x := g.a3x, c3x := g.c3x, c4x := g.c4x } : (Gen.geodesic.c.GeodGeodesic α))

def Gen.geodesic.c.GeodGeodesicLine.from_GeodesicLine {α : Type} [Num α] (l : (Gen.geodesic.GeodesicLine α)) : (Gen.geodesic.c.GeodGeodesicLine α) :=
  ({ lat1 := l.lat1, lon1 := l.lon1, azi1 := l.azi1, a := l.a, f := l.f, salp1 := l.salp1, calp1 := l.calp1, a13 := l.a13, s13 := l.s13, b := l.b, c2 := l.c2, f1 := l.f1, salp0 := l.salp0, calp0 := l.calp0, k2 := l.k2, ssig1 := l.ssig1, csig1 := l.csig1, dn1 := l.dn1, stau1 := l.stau1, ctau1 := l.ctau1, somg1 := l.somg1, comg1 := l.comg1, a1m1 := l.a1m1, a2m1 := l.a2m1, a3c := l.a3c, b11 := l.b11, b21 := l.b21, b31 := l.b31, a4 := l.a4, b41 := l.b41, c1a := l.c1a, c1pa := l.c1pa, c2a := l.c2a, c3a := l.c3a, c4a := l.c4a, caps := l.caps } : (Gen.geodesic.c.GeodGeodesicLine α))

def Gen.geodesic.c.GeodPolygon.from_Polygon {α : Type} [Num α] (p : (Gen.geodesic.Polygon α)) : (Gen.geodesic.c.GeodPolygon α) :=
  ({ lat := p.lat, lon := p.lon, lat0 := p.lat0, lon0 := p.lon0, area := p.area, perimeter := p.perimeter, polyline := if p.polyline then (1 : Int) else 0, crossings := p.crossings, num := p.num } : (Gen.geodesic.c.GeodPolygon α))

end ProjModel
