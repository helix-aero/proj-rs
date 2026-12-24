-- Written by formal/extract from src/projections/mod_ster.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.mod_ster.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "alsk" | "gs50" | "gs48" | "lee_os" | "mil_os" => some #[] | _ => none

def Gen.projections.mod_ster.ALASKA_ES {α : Type} [Num α] : α :=
  (0.00676866 : α)

structure Gen.projections.mod_ster.Complex (α : Type) where
  re : α
  im : α
deriving Inhabited

def Gen.projections.mod_ster.c {α : Type} [Num α] (re : α) (im : α) : (Gen.projections.mod_ster.Complex α) :=
  ({ re := re, im := im } : (Gen.projections.mod_ster.Complex α))

def Gen.projections.mod_ster.ALSK_E {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.9945303 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0052083 : α) (-0.0027404 : α), (Gen.projections.mod_ster.c (α := α)) (0.0072721 : α) (0.0048181 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0151089 : α) (-0.1932526 : α), (Gen.projections.mod_ster.c (α := α)) (0.0642675 : α) (-0.1381226 : α), (Gen.projections.mod_ster.c (α := α)) (0.3582802 : α) (-0.2884586 : α)]

def Gen.projections.mod_ster.ALSK_S {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.9972523 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0052513 : α) (-0.0041175 : α), (Gen.projections.mod_ster.c (α := α)) (0.0074606 : α) (0.0048125 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0153783 : α) (-0.1968253 : α), (Gen.projections.mod_ster.c (α := α)) (0.0636871 : α) (-0.1408027 : α), (Gen.projections.mod_ster.c (α := α)) (0.3660976 : α) (-0.2937382 : α)]

def Gen.projections.mod_ster.EPSLN {α : Type} [Num α] : α :=
  (1.0e-12 : α)

def Gen.projections.mod_ster.GS48 {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.98879 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (-0.050909 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.075528 : α) (0.0 : α)]

def Gen.projections.mod_ster.GS50_E {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.9827497 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0210669 : α) (0.0053804 : α), (Gen.projections.mod_ster.c (α := α)) (-0.1031415 : α) (-0.0571664 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0323337 : α) (-0.0322847 : α), (Gen.projections.mod_ster.c (α := α)) (0.0502303 : α) (0.1211983 : α), (Gen.projections.mod_ster.c (α := α)) (0.0251805 : α) (0.0895678 : α),
    (Gen.projections.mod_ster.c (α := α)) (-0.0012315 : α) (-0.1416121 : α), (Gen.projections.mod_ster.c (α := α)) (0.0072202 : α) (-0.1317091 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0194029 : α) (0.0759677 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0210072 : α) (0.0834037 : α)]

def Gen.projections.mod_ster.GS50_S {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.9842990 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0211642 : α) (0.0037608 : α), (Gen.projections.mod_ster.c (α := α)) (-0.1036018 : α) (-0.0575102 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0329095 : α) (-0.0320119 : α), (Gen.projections.mod_ster.c (α := α)) (0.0499471 : α) (0.1223335 : α), (Gen.projections.mod_ster.c (α := α)) (0.0260460 : α) (0.0899805 : α),
    (Gen.projections.mod_ster.c (α := α)) (0.0007388 : α) (-0.1435792 : α), (Gen.projections.mod_ster.c (α := α)) (0.0075848 : α) (-0.1334108 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0216473 : α) (0.0776645 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0225161 : α) (0.0853673 : α)]

def Gen.projections.mod_ster.LEE_OS {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.721316 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0088162 : α) (-0.00617325 : α)]

def Gen.projections.mod_ster.MIL_OS {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.924500 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.019430 : α) (0.0 : α)]

structure Gen.projections.mod_ster.ModSter (α : Type) where
  coeff : (Array (Gen.projections.mod_ster.Complex α))
  phi0 : α
  schio : α
  cchio : α
  e : α
  inverse_scale : α
deriving Inhabited

def Gen.projections.mod_ster.conformal {α : Type} [Num α] (phi : α) (e : α) : α :=
  (let esphi := e * (Num.sin phi); let ratio := Num.powf (((1.0 : α) - esphi) / ((1.0 : α) + esphi)) ((0.5 : α) * e); ((2.0 : α) * (Num.atan ((Num.tan (((Rs.fracPi2 : α) + phi) * (0.5 : α))) * ratio))) - (Rs.fracPi2 : α))

def Gen.projections.mod_ster.zpoly1 {α : Type} [Num α] (z : (Gen.projections.mod_ster.Complex α)) (coeff : (Array (Gen.projections.mod_ster.Complex α))) : (Gen.projections.mod_ster.Complex α) := Id.run do
  let mut a := Rs.idx coeff ((Int.ofNat coeff.size) - (1 : Int))
  for term in Rs.slice coeff.reverse (1 : Int) (Int.ofNat coeff.reverse.size) do
    let t := a.re
    a := ({ a with re := (term.re + (z.re * t)) - (z.im * a.im) } : (Gen.projections.mod_ster.Complex α))
    a := ({ a with im := (term.im + (z.re * a.im)) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
  let t := a.re
  a := ({ a with re := (z.re * t) - (z.im * a.im) } : (Gen.projections.mod_ster.Complex α))
  a := ({ a with im := (z.re * a.im) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
  return a

def Gen.projections.mod_ster.ModSter.forward {α : Type} [Num α] (self : (Gen.projections.mod_ster.ModSter α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let chi := (Gen.projections.mod_ster.conformal (α := α)) phi self.e
  let (schi, cchi) := (Num.sin chi, Num.cos chi)
  let (sinlon, coslon) := (Num.sin lam, Num.cos lam)
  let denom := ((1.0 : α) + (self.schio * schi)) + ((self.cchio * cchi) * coslon)
  if Num.eq denom (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let scale := (2.0 : α) / denom
  let point := (Gen.projections.mod_ster.zpoly1 (α := α)) ({ re := (scale * cchi) * sinlon, im := scale * ((self.cchio * schi) - ((self.schio * cchi) * coslon)) } : (Gen.projections.mod_ster.Complex α)) self.coeff
  return (point.re, point.im)

def Gen.projections.mod_ster.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

def Gen.projections.mod_ster.aasin {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.mod_ster.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin value

def Gen.projections.mod_ster.conformal_inverse_step {α : Type} [Num α] (chi : α) (phi : α) (esphi : α) (e : α) : α :=
  (let ratio := Num.powf (((1.0 : α) + esphi) / ((1.0 : α) - esphi)) ((0.5 : α) * e); (((2.0 : α) * (Num.atan ((Num.tan (((Rs.fracPi2 : α) + chi) * (0.5 : α))) * ratio))) - (Rs.fracPi2 : α)) - phi)

def Gen.projections.mod_ster.zpolyd1 {α : Type} [Num α] (z : (Gen.projections.mod_ster.Complex α)) (coeff : (Array (Gen.projections.mod_ster.Complex α))) : ((Gen.projections.mod_ster.Complex α) × (Gen.projections.mod_ster.Complex α)) := Id.run do
  let mut index := (Int.ofNat coeff.size) - (1 : Int)
  let mut a := Rs.idx coeff index
  let mut b := a
  let mut first := true
  for _ in [0:Rs.loopFuel] do
    if ¬ (index > (0 : Int)) then break
    if first = true then
      first := false
    else
      let t := b.re
      b := ({ b with re := (a.re + (z.re * t)) - (z.im * b.im) } : (Gen.projections.mod_ster.Complex α))
      b := ({ b with im := (a.im + (z.re * b.im)) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
    index := index - (1 : Int)
    let t := a.re
    a := ({ a with re := ((Rs.idx coeff index).re + (z.re * t)) - (z.im * a.im) } : (Gen.projections.mod_ster.Complex α))
    a := ({ a with im := ((Rs.idx coeff index).im + (z.re * a.im)) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
  let t := b.re
  b := ({ b with re := (a.re + (z.re * t)) - (z.im * b.im) } : (Gen.projections.mod_ster.Complex α))
  b := ({ b with im := (a.im + (z.re * b.im)) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
  let t'1 := a.re
  a := ({ a with re := (z.re * t'1) - (z.im * a.im) } : (Gen.projections.mod_ster.Complex α))
  a := ({ a with im := (z.re * a.im) + (z.im * t'1) } : (Gen.projections.mod_ster.Complex α))
  return (a, b)

def Gen.projections.mod_ster.ModSter.inverse {α : Type} [Num α] (self : (Gen.projections.mod_ster.ModSter α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let (x'1, y'2) := (x * self.inverse_scale, y * self.inverse_scale)
  let mut point := ({ re := x'1, im := y'2 } : (Gen.projections.mod_ster.Complex α))
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let (value, derivative) := (Gen.projections.mod_ster.zpolyd1 (α := α)) point self.coeff
    let mut value := value
    value := ({ value with re := value.re - x'1 } : (Gen.projections.mod_ster.Complex α))
    value := ({ value with im := value.im - y'2 } : (Gen.projections.mod_ster.Complex α))
    let den := (derivative.re * derivative.re) + (derivative.im * derivative.im)
    if Num.eq den (0.0 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let d_re := (-((value.re * derivative.re) + (value.im * derivative.im))) / den
    let d_im := (-((value.im * derivative.re) - (value.re * derivative.im))) / den
    point := ({ point with re := point.re + d_re } : (Gen.projections.mod_ster.Complex α))
    point := ({ point with im := point.im + d_im } : (Gen.projections.mod_ster.Complex α))
    if ((Num.abs d_re) + (Num.abs d_im)) ≤ (Gen.projections.mod_ster.EPSLN (α := α) : α) then
      converged := true
      break
  if ¬ (converged = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let rh := Num.hypot point.re point.im
  if rh ≤ (Gen.projections.mod_ster.EPSLN (α := α) : α) then
    return ((0.0 : α), self.phi0)
  let z := (2.0 : α) * (Num.atan ((0.5 : α) * rh))
  let (sinz, cosz) := (Num.sin z, Num.cos z)
  let t'3 ← (Gen.projections.mod_ster.aasin (α := α)) ((cosz * self.schio) + (((point.im * sinz) * self.cchio) / rh))
  let chi := t'3
  let mut phi := chi
  let mut phi_ok := false
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let esphi := self.e * (Num.sin phi)
    let dphi := (Gen.projections.mod_ster.conformal_inverse_step (α := α)) chi phi esphi self.e
    phi := phi + dphi
    if (Num.abs dphi) ≤ (Gen.projections.mod_ster.EPSLN (α := α) : α) then
      phi_ok := true
      break
  if ¬ (phi_ok = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let lam := Num.atan2 (point.re * sinz) (((rh * self.cchio) * cosz) - ((point.im * self.schio) * sinz))
  return (lam, phi)

def Gen.projections.mod_ster.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let input_e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let input_es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let input_a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth
  let ellipsoid := decide (¬ Num.eq input_es (0.0 : α))
  let mut t'1 : (α × α × (Array (Gen.projections.mod_ster.Complex α)) × α × α) := default
  let t'2 := name
  match t'2 with
  | "mil_os" =>
    t'1 := ((20.0 : α), (18.0 : α), (Gen.projections.mod_ster.MIL_OS (α := α) : (Array (Gen.projections.mod_ster.Complex α))), input_a, (0.0 : α))
  | "lee_os" =>
    t'1 := ((-165.0 : α), (-10.0 : α), (Gen.projections.mod_ster.LEE_OS (α := α) : (Array (Gen.projections.mod_ster.Complex α))), input_a, (0.0 : α))
  | "gs48" =>
    t'1 := ((-96.0 : α), (39.0 : α), (Gen.projections.mod_ster.GS48 (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
  | "alsk" =>
    if (ellipsoid = true) then
      t'1 := ((-152.0 : α), (64.0 : α), (Gen.projections.mod_ster.ALSK_E (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6378206.4 : α), (Gen.projections.mod_ster.ALASKA_ES (α := α) : α))
    else
      match t'2 with
      | "alsk" =>
        t'1 := ((-152.0 : α), (64.0 : α), (Gen.projections.mod_ster.ALSK_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
      | "gs50" =>
        if (ellipsoid = true) then
          t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_E (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6378206.4 : α), (Gen.projections.mod_ster.ALASKA_ES (α := α) : α))
        else
          match t'2 with
          | "gs50" =>
            t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
          | _ =>
            return none
      | _ =>
        match t'2 with
        | "gs50" =>
          t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
        | _ =>
          return none
  | _ =>
    match t'2 with
    | "alsk" =>
      t'1 := ((-152.0 : α), (64.0 : α), (Gen.projections.mod_ster.ALSK_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
    | "gs50" =>
      if (ellipsoid = true) then
        t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_E (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6378206.4 : α), (Gen.projections.mod_ster.ALASKA_ES (α := α) : α))
      else
        match t'2 with
        | "gs50" =>
          t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
        | _ =>
          return none
    | _ =>
      match t'2 with
      | "gs50" =>
        t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
      | _ =>
        return none
  let (lam0_deg, phi0_deg, coeff, a, es) := t'1
  let e := if (match name with | "mil_os" | "lee_os" | "gs48" => true | _ => false) = true then input_e else (Num.sqrt es)
  let phi0 := Rs.toRadians phi0_deg
  let chio := if ¬ Num.eq es (0.0 : α) then ((Gen.projections.mod_ster.conformal (α := α)) phi0 e) else phi0
  let mut placed := frame
  let t'19 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) a es)
  placed := ({ placed with earth := t'19 } : (Gen.engine.Frame α))
  placed := ({ placed with factor_es := es } : (Gen.engine.Frame α))
  placed := ({ placed with lam0 := Rs.toRadians lam0_deg } : (Gen.engine.Frame α))
  placed := ({ placed with phi0 := phi0 } : (Gen.engine.Frame α))
  return some (Gen.engine.classic_step (α := α) placed (Gen.projections.mod_ster.ModSter.forward (α := α) ({ coeff := coeff, phi0 := phi0, schio := Num.sin chio, cchio := Num.cos chio, e := e, inverse_scale := a / input_a } : (Gen.projections.mod_ster.ModSter α))) (Gen.projections.mod_ster.ModSter.inverse (α := α) ({ coeff := coeff, phi0 := phi0, schio := Num.sin chio, cchio := Num.cos chio, e := e, inverse_scale := a / input_a } : (Gen.projections.mod_ster.ModSter α))))

end ProjModel
