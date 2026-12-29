-- Written by formal/extract from src/projmath.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.fmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projmath.msfn {α : Type} [Num α] (sinphi : α) (cosphi : α) (es : α) : α :=
  cosphi / (Num.sqrt ((1.0 : α) - ((es * sinphi) * sinphi)))

@[nospecialize] def Gen.projmath.atanh {α : Type} [Num α] (x : α) : α :=
  ((Gen.fmath.atanh_small (α := α)) x).getD ((Gen.fmath.atanh_libm (α := α)) x)

@[nospecialize] def Gen.projmath.tsfn {α : Type} [Num α] (phi : α) (sinphi : α) (e : α) : α :=
  (let cosphi := Num.cos phi; let factor := if sinphi > (0.0 : α) then (cosphi / ((1.0 : α) + sinphi)) else (((1.0 : α) - sinphi) / cosphi); (Num.exp (e * ((Gen.projmath.atanh (α := α)) (e * sinphi)))) * factor)

inductive Gen.projmath.AuxLat where
  | Geographic
  | Parametric
  | Geocentric
  | Rectifying
  | Conformal
  | Authalic
deriving Inhabited, Repr, DecidableEq
def Gen.projmath.AuxLat.toIdx : Gen.projmath.AuxLat → Int
  | .Geographic => 0
  | .Parametric => 1
  | .Geocentric => 2
  | .Rectifying => 3
  | .Conformal => 4
  | .Authalic => 5

@[nospecialize] def Gen.projmath.AUX_NUMBER {α : Type} [Num α] : Int :=
  (6 : Int)

@[nospecialize] def Gen.projmath.AuxLat.index {α : Type} [Num α] (self : Gen.projmath.AuxLat) : Int :=
  match self with | Gen.projmath.AuxLat.Geographic => (0 : Int) | Gen.projmath.AuxLat.Parametric => (1 : Int) | Gen.projmath.AuxLat.Geocentric => (2 : Int) | Gen.projmath.AuxLat.Rectifying => (3 : Int) | Gen.projmath.AuxLat.Conformal => (4 : Int) | Gen.projmath.AuxLat.Authalic => (5 : Int)

@[nospecialize] def Gen.projmath.COEFFS {α : Type} [Num α] : (Array α) :=
  #[(3.0 : α) / (2.0 : α), (-27.0 : α) / (32.0 : α), (269.0 : α) / (512.0 : α), (21.0 : α) / (16.0 : α), (-55.0 : α) / (32.0 : α), (6759.0 : α) / (4096.0 : α),
    (151.0 : α) / (96.0 : α), (-417.0 : α) / (128.0 : α), (1097.0 : α) / (512.0 : α), (-15543.0 : α) / (2560.0 : α), (8011.0 : α) / (2560.0 : α), (293393.0 : α) / (61440.0 : α),
    (2.0 : α), (-2.0 : α) / (3.0 : α), (-2.0 : α), (116.0 : α) / (45.0 : α), (26.0 : α) / (45.0 : α), (-2854.0 : α) / (675.0 : α),
    (7.0 : α) / (3.0 : α), (-8.0 : α) / (5.0 : α), (-227.0 : α) / (45.0 : α), (2704.0 : α) / (315.0 : α), (2323.0 : α) / (945.0 : α), (56.0 : α) / (15.0 : α),
    (-136.0 : α) / (35.0 : α), (-1262.0 : α) / (105.0 : α), (73814.0 : α) / (2835.0 : α), (4279.0 : α) / (630.0 : α), (-332.0 : α) / (35.0 : α), (-399572.0 : α) / (14175.0 : α),
    (4174.0 : α) / (315.0 : α), (-144838.0 : α) / (6237.0 : α), (601676.0 : α) / (22275.0 : α), (4.0 : α) / (3.0 : α), (4.0 : α) / (45.0 : α), (-16.0 : α) / (35.0 : α),
    (-2582.0 : α) / (14175.0 : α), (60136.0 : α) / (467775.0 : α), (28112932.0 : α) / (212837625.0 : α), (46.0 : α) / (45.0 : α), (152.0 : α) / (945.0 : α), (-11966.0 : α) / (14175.0 : α),
    (-21016.0 : α) / (51975.0 : α), (251310128.0 : α) / (638512875.0 : α), (3044.0 : α) / (2835.0 : α), (3802.0 : α) / (14175.0 : α), (-94388.0 : α) / (66825.0 : α), (-8797648.0 : α) / (10945935.0 : α),
    (6059.0 : α) / (4725.0 : α), (41072.0 : α) / (93555.0 : α), (-1472637812.0 : α) / (638512875.0 : α), (768272.0 : α) / (467775.0 : α), (455935736.0 : α) / (638512875.0 : α), (4210684958.0 : α) / (1915538625.0 : α),
    (-3.0 : α) / (2.0 : α), (9.0 : α) / (16.0 : α), (-3.0 : α) / (32.0 : α), (15.0 : α) / (16.0 : α), (-15.0 : α) / (32.0 : α), (135.0 : α) / (2048.0 : α),
    (-35.0 : α) / (48.0 : α), (105.0 : α) / (256.0 : α), (315.0 : α) / (512.0 : α), (-189.0 : α) / (512.0 : α), (-693.0 : α) / (1280.0 : α), (1001.0 : α) / (2048.0 : α),
    (1.0 : α) / (2.0 : α), (-2.0 : α) / (3.0 : α), (5.0 : α) / (16.0 : α), (41.0 : α) / (180.0 : α), (-127.0 : α) / (288.0 : α), (7891.0 : α) / (37800.0 : α),
    (13.0 : α) / (48.0 : α), (-3.0 : α) / (5.0 : α), (557.0 : α) / (1440.0 : α), (281.0 : α) / (630.0 : α), (-1983433.0 : α) / (1935360.0 : α), (61.0 : α) / (240.0 : α),
    (-103.0 : α) / (140.0 : α), (15061.0 : α) / (26880.0 : α), (167603.0 : α) / (181440.0 : α), (49561.0 : α) / (161280.0 : α), (-179.0 : α) / (168.0 : α), (6601661.0 : α) / (7257600.0 : α),
    (34729.0 : α) / (80640.0 : α), (-3418889.0 : α) / (1995840.0 : α), (212378941.0 : α) / (319334400.0 : α), (-2.0 : α), (2.0 : α) / (3.0 : α), (4.0 : α) / (3.0 : α),
    (-82.0 : α) / (45.0 : α), (32.0 : α) / (45.0 : α), (4642.0 : α) / (4725.0 : α), (5.0 : α) / (3.0 : α), (-16.0 : α) / (15.0 : α), (-13.0 : α) / (9.0 : α),
    (904.0 : α) / (315.0 : α), (-1522.0 : α) / (945.0 : α), (-26.0 : α) / (15.0 : α), (34.0 : α) / (21.0 : α), (8.0 : α) / (5.0 : α), (-12686.0 : α) / (2835.0 : α),
    (1237.0 : α) / (630.0 : α), (-12.0 : α) / (5.0 : α), (-24832.0 : α) / (14175.0 : α), (-734.0 : α) / (315.0 : α), (109598.0 : α) / (31185.0 : α), (444337.0 : α) / (155925.0 : α),
    (-1.0 : α) / (2.0 : α), (2.0 : α) / (3.0 : α), (-37.0 : α) / (96.0 : α), (1.0 : α) / (360.0 : α), (81.0 : α) / (512.0 : α), (-96199.0 : α) / (604800.0 : α),
    (-1.0 : α) / (48.0 : α), (-1.0 : α) / (15.0 : α), (437.0 : α) / (1440.0 : α), (-46.0 : α) / (105.0 : α), (1118711.0 : α) / (3870720.0 : α), (-17.0 : α) / (480.0 : α),
    (37.0 : α) / (840.0 : α), (209.0 : α) / (4480.0 : α), (-5569.0 : α) / (90720.0 : α), (-4397.0 : α) / (161280.0 : α), (11.0 : α) / (504.0 : α), (830251.0 : α) / (7257600.0 : α),
    (-4583.0 : α) / (161280.0 : α), (108847.0 : α) / (3991680.0 : α), (-20648693.0 : α) / (638668800.0 : α), (-4.0 : α) / (3.0 : α), (-4.0 : α) / (45.0 : α), (88.0 : α) / (315.0 : α),
    (538.0 : α) / (4725.0 : α), (20824.0 : α) / (467775.0 : α), (-44732.0 : α) / (2837835.0 : α), (34.0 : α) / (45.0 : α), (8.0 : α) / (105.0 : α), (-2482.0 : α) / (14175.0 : α),
    (-37192.0 : α) / (467775.0 : α), (-12467764.0 : α) / (212837625.0 : α), (-1532.0 : α) / (2835.0 : α), (-898.0 : α) / (14175.0 : α), (54968.0 : α) / (467775.0 : α), (100320856.0 : α) / (1915538625.0 : α),
    (6007.0 : α) / (14175.0 : α), (24496.0 : α) / (467775.0 : α), (-5884124.0 : α) / (70945875.0 : α), (-23356.0 : α) / (66825.0 : α), (-839792.0 : α) / (19348875.0 : α), (570284222.0 : α) / (1915538625.0 : α)]

@[nospecialize] def Gen.projmath.ORDER {α : Type} [Num α] : Int :=
  (6 : Int)

@[nospecialize] def Gen.projmath.PTRS {α : Type} [Num α] : (Array Int) :=
  #[(0 : Int), (0 : Int), (0 : Int), (0 : Int), (12 : Int), (33 : Int),
    (54 : Int), (54 : Int), (54 : Int), (54 : Int), (54 : Int), (54 : Int),
    (54 : Int), (54 : Int), (54 : Int), (54 : Int), (54 : Int), (54 : Int),
    (54 : Int), (66 : Int), (66 : Int), (66 : Int), (66 : Int), (87 : Int),
    (87 : Int), (108 : Int), (108 : Int), (108 : Int), (129 : Int), (129 : Int),
    (129 : Int), (150 : Int), (150 : Int), (150 : Int), (150 : Int), (150 : Int),
    (150 : Int)]

@[nospecialize] def Gen.projmath.polyval {α : Type} [Num α] (x : α) (p : (Array α)) (n : Int) : α := Id.run do
  let mut n := n
  if n < (0 : Int) then
    return (0.0 : α)
  let mut y := Rs.idx p (Rs.wrapU 64 n)
  for _ in [0:Rs.loopFuel] do
    if ¬ (n > (0 : Int)) then break
    n := n - (1 : Int)
    if True then
      y := (y * x) + (Rs.idx p (Rs.wrapU 64 n))
  return y

@[nospecialize] def Gen.projmath.auxlat_coeffs {α : Type} [Num α] (n : α) (auxin : Gen.projmath.AuxLat) (auxout : Gen.projmath.AuxLat) : (Option (Array α)) := Id.run do
  let k := ((Gen.projmath.AUX_NUMBER (α := α) : Int) * (Gen.projmath.AuxLat.index (α := α) auxout)) + (Gen.projmath.AuxLat.index (α := α) auxin)
  let mut o := Rs.idx (Gen.projmath.PTRS (α := α) : (Array Int)) k
  if o = (Rs.idx (Gen.projmath.PTRS (α := α) : (Array Int)) (k + (1 : Int))) then
    return none
  let mut d := n
  let n2 := n * n
  let mut f := Array.replicate (Int.toNat (Gen.projmath.ORDER (α := α) : Int)) (0.0 : α)
  if ((Gen.projmath.AuxLat.toIdx auxin) ≤ (Gen.projmath.AuxLat.toIdx Gen.projmath.AuxLat.Rectifying)) ∧ ((Gen.projmath.AuxLat.toIdx auxout) ≤ (Gen.projmath.AuxLat.toIdx Gen.projmath.AuxLat.Rectifying)) then
    for t'2 in Rs.rangeI 0 (Int.ofNat f.size) do
      let l := t'2
      let t'5 := t'2
      let m := Int.tdiv (((Gen.projmath.ORDER (α := α) : Int) - l) - (1 : Int)) (2 : Int)
      f := Rs.setIdx f t'5 (d * ((Gen.projmath.polyval (α := α)) n2 (Rs.slice (Gen.projmath.COEFFS (α := α) : (Array α)) o (Int.ofNat (Gen.projmath.COEFFS (α := α) : (Array α)).size)) ((if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD (0 : Int))))
      o := o + (m + (1 : Int))
      d := d * n
  else
    for t'7 in Rs.rangeI 0 (Int.ofNat f.size) do
      let l := t'7
      let t'10 := t'7
      let m := ((Gen.projmath.ORDER (α := α) : Int) - l) - (1 : Int)
      f := Rs.setIdx f t'10 (d * ((Gen.projmath.polyval (α := α)) n (Rs.slice (Gen.projmath.COEFFS (α := α) : (Array α)) o (Int.ofNat (Gen.projmath.COEFFS (α := α) : (Array α)).size)) ((if (-(2 ^ 31)) ≤ m ∧ m ≤ (2 ^ 31 - 1) then Except.ok m else Except.error ()).toOption.getD (0 : Int))))
      o := o + (m + (1 : Int))
      d := d * n
  return some f

@[nospecialize] def Gen.projmath.clenshaw {α : Type} [Num α] (szeta : α) (czeta : α) (f : (Array α)) : α := Id.run do
  let mut u0 := (0.0 : α)
  let mut u1 := (0.0 : α)
  let x := ((2.0 : α) * (czeta - szeta)) * (czeta + szeta)
  let mut k := Int.ofNat f.size
  for _ in [0:Rs.loopFuel] do
    if ¬ (k > (0 : Int)) then break
    k := k - (1 : Int)
    let t := ((x * u0) - u1) + (Rs.idx f k)
    u1 := u0
    u0 := t
  return (((2.0 : α) * szeta) * czeta) * u0

@[nospecialize] def Gen.projmath.auxlat_convert_sincos {α : Type} [Num α] (zeta : α) (szeta : α) (czeta : α) (f : (Array α)) : α :=
  zeta + ((Gen.projmath.clenshaw (α := α)) szeta czeta f)

@[nospecialize] def Gen.projmath.auxlat_convert {α : Type} [Num α] (zeta : α) (f : (Array α)) : α :=
  (Gen.projmath.auxlat_convert_sincos (α := α)) zeta (Num.sin zeta) (Num.cos zeta) f

@[nospecialize] def Gen.projmath.rectifying_radius {α : Type} [Num α] (n : α) : α :=
  (let COEFF_RAD : (Array α) := #[(1.0 : α), (0.25 : α), (1.0 : α) / (64.0 : α), (1.0 : α) / (256.0 : α)]; ((Gen.projmath.polyval (α := α)) (n * n) COEFF_RAD (3 : Int)) / ((1.0 : α) + n))

@[nospecialize] def Gen.projmath.sinhpsi2tanphi {α : Type} [Num α] (taup : α) (e : α) : (Except Unit α) := do
  let rooteps := Num.sqrt (Num.epsilon : α)
  let tol := rooteps / (10.0 : α)
  let tmax := (2.0 : α) / rooteps
  let e2m := (1.0 : α) - (e * e)
  let stol := tol * (Num.max (1.0 : α) (Num.abs taup))
  let mut tau := if (Num.abs taup) > (70.0 : α) then (taup * (Num.exp (e * ((Gen.projmath.atanh (α := α)) e)))) else (taup / e2m)
  if ¬ ((Num.abs tau) < tmax) then
    return tau
  let mut i := (5 : Int)
  for _ in [0:Rs.loopFuel] do
    if i = (0 : Int) then
      throw ()
    let tau1 := Num.sqrt ((1.0 : α) + (tau * tau))
    let sig := (Gen.fmath.sinh (α := α)) (e * ((Gen.projmath.atanh (α := α)) ((e * tau) / tau1)))
    let taupa := ((Num.sqrt ((1.0 : α) + (sig * sig))) * tau) - (sig * tau1)
    let dtau := ((taup - taupa) * ((1.0 : α) + (e2m * (tau * tau)))) / ((e2m * tau1) * (Num.sqrt ((1.0 : α) + (taupa * taupa))))
    tau := tau + dtau
    if ¬ ((Num.abs dtau) ≥ stol) then
      break
    i := i - (1 : Int)
  return tau

@[nospecialize] def Gen.projmath.phi2 {α : Type} [Num α] (ts : α) (e : α) : (Except Unit α) := do
  let taup := (((1.0 : α) / ts) - ts) / (2.0 : α)
  let t'1 ← (Gen.projmath.sinhpsi2tanphi (α := α)) taup e
  return Num.atan t'1

structure Gen.projmath.Meridian (α : Type) where
  radius : α
  to_mu : (Array α)
  to_phi : (Array α)
deriving Inhabited

@[nospecialize] def Gen.projmath.Meridian.forward {α : Type} [Num α] (self : (Gen.projmath.Meridian α)) (phi : α) : α :=
  self.radius * ((Gen.projmath.auxlat_convert (α := α)) phi self.to_mu)

@[nospecialize] def Gen.projmath.Meridian.new {α : Type} [Num α] (n : α) : (Gen.projmath.Meridian α) :=
  ({ radius := (Gen.projmath.rectifying_radius (α := α)) n, to_mu := ((Gen.projmath.auxlat_coeffs (α := α)) n Gen.projmath.AuxLat.Geographic Gen.projmath.AuxLat.Rectifying).getD default, to_phi := ((Gen.projmath.auxlat_coeffs (α := α)) n Gen.projmath.AuxLat.Rectifying Gen.projmath.AuxLat.Geographic).getD default } : (Gen.projmath.Meridian α))

@[nospecialize] def Gen.projmath.Meridian.inverse {α : Type} [Num α] (self : (Gen.projmath.Meridian α)) (distance : α) : α :=
  (Gen.projmath.auxlat_convert (α := α)) (distance / self.radius) self.to_phi

@[nospecialize] def Gen.projmath.authalic_q {α : Type} [Num α] (sinphi : α) (e : α) (one_es : α) : α := Id.run do
  let EPSILON : α := (1.0e-7 : α)
  if e ≥ EPSILON then
    let e_sinphi := e * sinphi
    let one_minus := (1.0 : α) - (e_sinphi * e_sinphi)
    if Num.eq one_minus (0.0 : α) then
      return (Num.infinity : α)
    return one_es * ((sinphi / one_minus) + (((Gen.projmath.atanh (α := α)) e_sinphi) / e))
  else
    return (2.0 : α) * sinphi

@[nospecialize] def Gen.projmath.SERIES_N {α : Type} [Num α] : α :=
  (0.01 : α)

@[nospecialize] def Gen.projmath.authalic_inverse {α : Type} [Num α] (beta : α) (n : α) (e : α) (es : α) (one_es : α) (qp : α) : α := Id.run do
  let to_geo := (Gen.projmath.auxlat_coeffs (α := α)) n Gen.projmath.AuxLat.Authalic Gen.projmath.AuxLat.Geographic
  let mut phi := (Option.map (fun (c : (Array α)) => (Gen.projmath.auxlat_convert (α := α)) beta c) to_geo).getD beta
  if (Num.abs n) < (Gen.projmath.SERIES_N (α := α) : α) then
    return phi
  let q := (Num.sin beta) * qp
  let q_div := q / one_es
  for _ in Rs.rangeI (0 : Int) (10 : Int) do
    let sinphi := Num.sin phi
    let cosphi := Num.cos phi
    let one_minus := (1.0 : α) - ((es * sinphi) * sinphi)
    let dphi := ((one_minus * one_minus) / ((2.0 : α) * cosphi)) * ((q_div - (sinphi / one_minus)) - (((Gen.projmath.atanh (α := α)) (e * sinphi)) / e))
    if ¬ ((Num.abs dphi) ≥ (1.0e-15 : α)) then
      break
    phi := phi + dphi
  return phi

@[nospecialize] def Gen.projmath.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

@[nospecialize] def Gen.projmath.aasin {α : Type} [Num α] (v : α) : (Except Unit α) := do
  let av := Num.abs v
  if av ≥ (1.0 : α) then
    if av > (Gen.projmath.ONE_TOL (α := α) : α) then
      throw ()
    return if v < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin v

@[nospecialize] def Gen.projmath.aacos {α : Type} [Num α] (v : α) : (Except Unit α) := do
  let av := Num.abs v
  if av ≥ (1.0 : α) then
    if av > (Gen.projmath.ONE_TOL (α := α) : α) then
      throw ()
    return if v < (0.0 : α) then (Num.pi : α) else (0.0 : α)
  return Num.acos v

@[nospecialize] def Gen.projmath.authalic_forward {α : Type} [Num α] (phi : α) (sinphi : α) (n : α) (e : α) (one_es : α) (qp : α) : α := Id.run do
  if (Num.abs n) < (Gen.projmath.SERIES_N (α := α) : α) then
    return (Option.map (fun (coeffs : (Array α)) => (Gen.projmath.auxlat_convert (α := α)) phi coeffs) ((Gen.projmath.auxlat_coeffs (α := α)) n Gen.projmath.AuxLat.Geographic Gen.projmath.AuxLat.Authalic)).getD phi
  let mut ratio := ((Gen.projmath.authalic_q (α := α)) sinphi e one_es) / qp
  if (Num.abs ratio) > (1.0 : α) then
    ratio := if ratio > (0.0 : α) then (1.0 : α) else (-1.0 : α)
  return Num.asin ratio

@[nospecialize] def Gen.projmath.half_turn {α : Type} [Num α] (lam : α) : (Except Unit α) :=
  (let EDGE : α := (1.0e-9 : α); if (Num.abs lam) ≤ ((Num.pi : α) + EDGE) then (.ok (Rs.clampF lam (-(Num.pi : α)) (Num.pi : α))) else (.error ()))

@[nospecialize] def Gen.projmath.ATOL {α : Type} [Num α] : α :=
  (1.0e-50 : α)

@[nospecialize] def Gen.projmath.aatan2 {α : Type} [Num α] (n : α) (d : α) : α :=
  if ((Num.abs n) < (Gen.projmath.ATOL (α := α) : α)) ∧ ((Num.abs d) < (Gen.projmath.ATOL (α := α) : α)) then (0.0 : α) else (Num.atan2 n d)

@[nospecialize] def Gen.projmath.asqrt {α : Type} [Num α] (v : α) : α :=
  if v ≤ (0.0 : α) then (0.0 : α) else (Num.sqrt v)

end ProjModel
