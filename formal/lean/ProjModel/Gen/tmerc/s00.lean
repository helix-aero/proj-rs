-- Written by formal/extract from src/tmerc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.coord
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error
import ProjModel.Gen.fmath
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.tmerc.Tmerc (α : Type) where
  a : α
  ra : α
  lam0 : α
  x0 : α
  y0 : α
  qn : α
  zb : α
  cgb : (Array α)
  cbg : (Array α)
  utg : (Array α)
  gtu : (Array α)
deriving Inhabited

@[nospecialize] def Gen.tmerc.engsager {α : Type} [Num α] (n : α) (k0 : α) (phi0 : α) : (α × α × (Array α) × (Array α) × (Array α) × (Array α)) :=
  (let coefficients := fun auxin auxout => ((Gen.projmath.auxlat_coeffs (α := α)) n auxin auxout).getD default; let cgb := coefficients Gen.projmath.AuxLat.Conformal Gen.projmath.AuxLat.Geographic; let cbg := coefficients Gen.projmath.AuxLat.Geographic Gen.projmath.AuxLat.Conformal; let utg := coefficients Gen.projmath.AuxLat.Rectifying Gen.projmath.AuxLat.Conformal; let gtu := coefficients Gen.projmath.AuxLat.Conformal Gen.projmath.AuxLat.Rectifying; let qn := k0 * ((Gen.projmath.rectifying_radius (α := α)) n); let z := (Gen.projmath.auxlat_convert (α := α)) phi0 cbg; let zb := (-qn) * ((Gen.projmath.auxlat_convert (α := α)) z gtu); (qn, zb, cgb, cbg, utg, gtu))

@[nospecialize] def Gen.tmerc.Tmerc.from_radians {α : Type} [Num α] (ell : (Gen.ellipsoid.Ellipsoid α)) (lam0 : α) (phi0 : α) (k0 : α) (x0 : α) (y0 : α) : (Gen.tmerc.Tmerc α) :=
  (let (qn, zb, cgb, cbg, utg, gtu) := (Gen.tmerc.engsager (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) ell) k0 phi0; ({ a := Gen.ellipsoid.Ellipsoid.a' (α := α) ell, ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) ell, lam0 := lam0, x0 := x0, y0 := y0, qn := qn, zb := zb, cgb := cgb, cbg := cbg, utg := utg, gtu := gtu } : (Gen.tmerc.Tmerc α)))

@[nospecialize] def Gen.tmerc.CE_LIMIT {α : Type} [Num α] : α :=
  (2.623395162778 : α)

@[nospecialize] def Gen.tmerc.ORDER {α : Type} [Num α] : Int :=
  (6 : Int)

@[nospecialize] def Gen.tmerc.clenshaw_complex {α : Type} [Num α] (a : (Array α)) (sin_arg_r : α) (cos_arg_r : α) (sinh_arg_i : α) (cosh_arg_i : α) : (α × α) := Id.run do
  let mut r := ((2.0 : α) * cos_arg_r) * cosh_arg_i
  let mut i := ((-2.0 : α) * sin_arg_r) * sinh_arg_i
  let mut hr1 := (0.0 : α)
  let mut hi1 := (0.0 : α)
  let mut hi := (0.0 : α)
  let mut hr := Rs.idx a ((Gen.tmerc.ORDER (α := α) : Int) - (1 : Int))
  for idx in (Rs.rangeI (0 : Int) ((Gen.tmerc.ORDER (α := α) : Int) - (1 : Int))).reverse do
    let hr2 := hr1
    let hi2 := hi1
    hr1 := hr
    hi1 := hi
    hr := (((-hr2) + (r * hr1)) - (i * hi1)) + (Rs.idx a idx)
    hi := ((-hi2) + (i * hr1)) + (r * hi1)
  r := sin_arg_r * cosh_arg_i
  i := cos_arg_r * sinh_arg_i
  return ((r * hr) - (i * hi), (r * hi) + (i * hr))

@[nospecialize] def Gen.tmerc.Tmerc.fwd_unit {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (lam : α) (phi : α) : (Except Gen.error.ProjectionError (α × α)) := do
  let mut cn := (Gen.projmath.auxlat_convert (α := α)) phi self.cbg
  let sin_cn := Num.sin cn
  let cos_cn := Num.cos cn
  let sin_ce := Num.sin lam
  let cos_ce := Num.cos lam
  let cos_cn_cos_ce := cos_cn * cos_ce
  cn := Num.atan2 sin_cn cos_cn_cos_ce
  let inv_denom := (1.0 : α) / ((Gen.fmath.hypot (α := α)) sin_cn cos_cn_cos_ce)
  let tan_ce := (sin_ce * cos_cn) * inv_denom
  let mut ce := (Gen.fmath.asinh (α := α)) tan_ce
  let two_inv := (2.0 : α) * inv_denom
  let two_inv_sq := two_inv * inv_denom
  let tmp_r := cos_cn_cos_ce * two_inv_sq
  let sin_arg_r := sin_cn * tmp_r
  let cos_arg_r := (cos_cn_cos_ce * tmp_r) - (1.0 : α)
  let sinh_arg_i := tan_ce * two_inv
  let cosh_arg_i := two_inv_sq - (1.0 : α)
  let (d_cn, d_ce) := (Gen.tmerc.clenshaw_complex (α := α)) self.gtu sin_arg_r cos_arg_r sinh_arg_i cosh_arg_i
  cn := cn + d_cn
  ce := ce + d_ce
  if (Num.abs ce) ≤ (Gen.tmerc.CE_LIMIT (α := α) : α) then
    return (self.qn * ce, (self.qn * cn) + self.zb)
  else
    throw Gen.error.ProjectionError.OutsideDomain

@[nospecialize] def Gen.tmerc.Tmerc.inv_unit {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (x : α) (y : α) : (Except Gen.error.ProjectionError (α × α)) := do
  let mut cn := (y - self.zb) / self.qn
  let mut ce := x / self.qn
  if (Num.abs ce) > (Gen.tmerc.CE_LIMIT (α := α) : α) then
    throw Gen.error.ProjectionError.OutsideDomain
  let sin_arg_r := Num.sin ((2.0 : α) * cn)
  let cos_arg_r := Num.cos ((2.0 : α) * cn)
  let exp_2_ce := Num.exp ((2.0 : α) * ce)
  let half_inv := (0.5 : α) / exp_2_ce
  let sinh_arg_i := ((0.5 : α) * exp_2_ce) - half_inv
  let cosh_arg_i := ((0.5 : α) * exp_2_ce) + half_inv
  let (d_cn, d_ce) := (Gen.tmerc.clenshaw_complex (α := α)) self.utg sin_arg_r cos_arg_r sinh_arg_i cosh_arg_i
  cn := cn + d_cn
  ce := ce + d_ce
  let sin_cn := Num.sin cn
  let cos_cn := Num.cos cn
  let sinh_ce := (Gen.fmath.sinh (α := α)) ce
  ce := Num.atan2 sinh_ce cos_cn
  let modulus := (Gen.fmath.hypot (α := α)) sinh_ce cos_cn
  let rr := (Gen.fmath.hypot (α := α)) sin_cn modulus
  let cn_geo := Num.atan2 sin_cn modulus
  let phi := (Gen.projmath.auxlat_convert_sincos (α := α)) cn_geo (sin_cn / rr) (modulus / rr) self.cgb
  return (ce, phi)

@[nospecialize] def Gen.tmerc.Tmerc.try_new {α : Type} [Num α] (ell : (Gen.ellipsoid.Ellipsoid α)) (lon0_deg : α) (lat0_deg : α) (k0 : α) (x0 : α) (y0 : α) : (Except Gen.error.ProjectionError (Gen.tmerc.Tmerc α)) := do
  if (((¬ ((Num.isFinite lon0_deg) = true)) ∨ (¬ ((Num.isFinite lat0_deg) = true))) ∨ (¬ ((Num.isFinite x0) = true))) ∨ (¬ ((Num.isFinite y0) = true)) then
    throw Gen.error.ProjectionError.NonFinite
  if (¬ ((Num.isFinite k0) = true)) ∨ (Num.eq k0 (0.0 : α)) then
    throw Gen.error.ProjectionError.InvalidScale
  return (Gen.tmerc.Tmerc.from_radians (α := α)) ell (Rs.toRadians lon0_deg) (Rs.toRadians lat0_deg) k0 x0 y0

@[nospecialize] def Gen.tmerc.Tmerc.forward_rad {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (lon_rad : α) (lat_rad : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) := do
  if ¬ ((Num.isFinite lon_rad) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let half := (Rs.fracPi2 : α)
  if (¬ ((Num.isFinite lat_rad) = true)) ∨ ((Num.abs lat_rad) > (half + (1.0e-12 : α))) then
    throw (if (Num.isFinite lat_rad) = true then Gen.error.ProjectionError.InvalidLatitude else Gen.error.ProjectionError.NonFinite)
  let phi := Rs.clampF lat_rad (-half) half
  let lam := (Gen.angle.adjlon (α := α)) (((Gen.angle.adjlon (α := α)) lon_rad) - self.lam0)
  let t'1 ← Gen.tmerc.Tmerc.fwd_unit (α := α) self lam phi
  let (x, y) := t'1
  return ({ east := (self.a * x) + self.x0, north := (self.a * y) + self.y0 } : (Gen.coord.Projected α))

@[nospecialize] def Gen.tmerc.Tmerc.inverse {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (xy : (Gen.coord.Projected α)) : (Except Gen.error.ProjectionError (Gen.coord.Geographic α)) := do
  if ¬ ((Gen.coord.Projected.is_finite (α := α) xy) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let t'1 ← Gen.tmerc.Tmerc.inv_unit (α := α) self ((xy.east - self.x0) * self.ra) ((xy.north - self.y0) * self.ra)
  let (lam, phi) := t'1
  return ({ lon_deg := Rs.toDegrees ((Gen.angle.adjlon (α := α)) (lam + self.lam0)), lat_deg := Rs.toDegrees phi } : (Gen.coord.Geographic α))

inductive Gen.tmerc.Hemisphere where
  | North
  | South
deriving Inhabited, Repr, DecidableEq
def Gen.tmerc.Hemisphere.toIdx : Gen.tmerc.Hemisphere → Int
  | .North => 0
  | .South => 1

structure Gen.tmerc.UtmZone where
  f0 : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.tmerc.utm_central_meridian {α : Type} [Num α] (zone : Gen.tmerc.UtmZone) : α :=
  ((((Num.ofInt zone.f0 : α) - (0.5 : α)) * (Num.pi : α)) / (30.0 : α)) - (Num.pi : α)

@[nospecialize] def Gen.tmerc.Tmerc.utm {α : Type} [Num α] (zone : Gen.tmerc.UtmZone) (hemisphere : Gen.tmerc.Hemisphere) (ell : (Gen.ellipsoid.Ellipsoid α)) : (Except Gen.error.ProjectionError (Gen.tmerc.Tmerc α)) :=
  (let lam0 := (Gen.tmerc.utm_central_meridian (α := α)) zone; let y0 := match hemisphere with | Gen.tmerc.Hemisphere.North => (0.0 : α) | Gen.tmerc.Hemisphere.South => (10000000.0 : α); .ok ((Gen.tmerc.Tmerc.from_radians (α := α)) ell lam0 (0.0 : α) (0.9996 : α) (500000.0 : α) y0))

@[nospecialize] def Gen.tmerc.UtmZone.number {α : Type} [Num α] (self : Gen.tmerc.UtmZone) : Int :=
  self.f0

@[nospecialize] def Gen.tmerc.UtmZone.try_new {α : Type} [Num α] (zone : Int) : (Except Gen.error.ProjectionError Gen.tmerc.UtmZone) := do
  let .ok zone'1 := if 0 ≤ zone ∧ zone ≤ (2 ^ 8 - 1) then Except.ok zone else Except.error ()
    | throw Gen.error.ProjectionError.InvalidZone
  if ¬ ((decide ((1 : Int) ≤ zone'1) && decide (zone'1 ≤ (60 : Int))) = true) then
    throw Gen.error.ProjectionError.InvalidZone
  return Gen.tmerc.UtmZone.mk zone'1

@[noinline, nospecialize] def Gen.tmerc.Tmerc.forward_rad_batch.hit {α : Type} [Num α] (a0 : (Gen.tmerc.Tmerc α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α)) :=
  dbgTrace "opaque tmerc::Tmerc::forward_rad_batch" fun _ => default
@[implemented_by Gen.tmerc.Tmerc.forward_rad_batch.hit] opaque Gen.tmerc.Tmerc.forward_rad_batch {α : Type} [Num α] (a0 : (Gen.tmerc.Tmerc α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

@[noinline, nospecialize] def Gen.tmerc.Tmerc.inverse_batch.hit {α : Type} [Num α] (a0 : (Gen.tmerc.Tmerc α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α)) :=
  dbgTrace "opaque tmerc::Tmerc::inverse_batch" fun _ => default
@[implemented_by Gen.tmerc.Tmerc.inverse_batch.hit] opaque Gen.tmerc.Tmerc.inverse_batch {α : Type} [Num α] (a0 : (Gen.tmerc.Tmerc α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

@[nospecialize] def Gen.tmerc.Tmerc.forward {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (lon_deg : α) (lat_deg : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) :=
  Gen.tmerc.Tmerc.forward_rad (α := α) self (Rs.toRadians lon_deg) (Rs.toRadians lat_deg)

@[noinline, nospecialize] def Gen.tmerc.Tmerc.forward_batch.hit {α : Type} [Num α] (a0 : (Gen.tmerc.Tmerc α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α)) :=
  dbgTrace "opaque tmerc::Tmerc::forward_batch" fun _ => default
@[implemented_by Gen.tmerc.Tmerc.forward_batch.hit] opaque Gen.tmerc.Tmerc.forward_batch {α : Type} [Num α] (a0 : (Gen.tmerc.Tmerc α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

@[nospecialize] def Gen.tmerc.Tmerc.forward_batch_portable {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (lon_deg : (Array α)) (lat_deg : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let half := (Rs.fracPi2 : α)
  let n := Int.ofNat lon_deg.size
  let mut i := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ ((i + (4 : Int)) ≤ n) then break
    let mut ok := Array.replicate (Int.toNat (4 : Int)) false
    let mut phi := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut lam := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    for k in Rs.rangeI (0 : Int) (4 : Int) do
      let lon_r := Rs.toRadians (Rs.idx lon_deg (i + k))
      let lat_r := Rs.toRadians (Rs.idx lat_deg (i + k))
      ok := Rs.setIdx ok k (((Num.isFinite lon_r) && (Num.isFinite lat_r)) && (decide ((Num.abs lat_r) ≤ (half + (1.0e-12 : α)))))
      phi := Rs.setIdx phi k (Rs.clampF lat_r (-half) half)
      lam := Rs.setIdx lam k (if (Rs.idx ok k) = true then ((Gen.angle.adjlon (α := α)) (((Gen.angle.adjlon (α := α)) lon_r) - self.lam0)) else (0.0 : α))
    let mut cn := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    for k in Rs.rangeI (0 : Int) (4 : Int) do
      cn := Rs.setIdx cn k ((Gen.projmath.auxlat_convert (α := α)) (Rs.idx phi k) self.cbg)
    let mut sin_cn := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut cos_cn := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut sin_ce := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut cos_ce := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    for k in Rs.rangeI (0 : Int) (4 : Int) do
      sin_cn := Rs.setIdx sin_cn k (Num.sin (Rs.idx cn k))
      cos_cn := Rs.setIdx cos_cn k (Num.cos (Rs.idx cn k))
      sin_ce := Rs.setIdx sin_ce k (Num.sin (Rs.idx lam k))
      cos_ce := Rs.setIdx cos_ce k (Num.cos (Rs.idx lam k))
    let mut ccc := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut inv := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut tan_ce := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut ce := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    for k in Rs.rangeI (0 : Int) (4 : Int) do
      ccc := Rs.setIdx ccc k ((Rs.idx cos_cn k) * (Rs.idx cos_ce k))
      cn := Rs.setIdx cn k (Num.atan2 (Rs.idx sin_cn k) (Rs.idx ccc k))
      inv := Rs.setIdx inv k ((1.0 : α) / ((Gen.fmath.hypot (α := α)) (Rs.idx sin_cn k) (Rs.idx ccc k)))
      tan_ce := Rs.setIdx tan_ce k (((Rs.idx sin_ce k) * (Rs.idx cos_cn k)) * (Rs.idx inv k))
      ce := Rs.setIdx ce k ((Gen.fmath.asinh (α := α)) (Rs.idx tan_ce k))
    let mut sa := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut ca := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut sh := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    let mut ch := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
    for k in Rs.rangeI (0 : Int) (4 : Int) do
      let two_inv := (2.0 : α) * (Rs.idx inv k)
      let two_inv_sq := two_inv * (Rs.idx inv k)
      let tmp_r := (Rs.idx ccc k) * two_inv_sq
      sa := Rs.setIdx sa k ((Rs.idx sin_cn k) * tmp_r)
      ca := Rs.setIdx ca k (((Rs.idx ccc k) * tmp_r) - (1.0 : α))
      sh := Rs.setIdx sh k ((Rs.idx tan_ce k) * two_inv)
      ch := Rs.setIdx ch k (two_inv_sq - (1.0 : α))
    for k in Rs.rangeI (0 : Int) (4 : Int) do
      let (d_cn, d_ce) := (Gen.tmerc.clenshaw_complex (α := α)) self.gtu (Rs.idx sa k) (Rs.idx ca k) (Rs.idx sh k) (Rs.idx ch k)
      cn := Rs.setIdx cn k ((Rs.idx cn k) + d_cn)
      ce := Rs.setIdx ce k ((Rs.idx ce k) + d_ce)
    for k in Rs.rangeI (0 : Int) (4 : Int) do
      if ¬ ((Rs.idx ok k) = true) then
        match Gen.tmerc.Tmerc.forward (α := α) self (Rs.idx lon_deg (i + k)) (Rs.idx lat_deg (i + k)) with
        | .ok xy =>
          east := Rs.setIdx east (i + k) xy.east
          north := Rs.setIdx north (i + k) xy.north
        | _ =>
          east := Rs.setIdx east (i + k) (Num.nan : α)
          north := Rs.setIdx north (i + k) (Num.nan : α)
      else
        if (Num.abs (Rs.idx ce k)) ≤ (Gen.tmerc.CE_LIMIT (α := α) : α) then
          east := Rs.setIdx east (i + k) ((self.a * (self.qn * (Rs.idx ce k))) + self.x0)
          north := Rs.setIdx north (i + k) ((self.a * ((self.qn * (Rs.idx cn k)) + self.zb)) + self.y0)
        else
          east := Rs.setIdx east (i + k) (Num.nan : α)
          north := Rs.setIdx north (i + k) (Num.nan : α)
    i := i + (4 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (i < n) then break
    match Gen.tmerc.Tmerc.forward (α := α) self (Rs.idx lon_deg i) (Rs.idx lat_deg i) with
    | .ok xy =>
      east := Rs.setIdx east i xy.east
      north := Rs.setIdx north i xy.north
    | _ =>
      east := Rs.setIdx east i (Num.nan : α)
      north := Rs.setIdx north i (Num.nan : α)
    i := i + (1 : Int)
  return (east, north)

end ProjModel
