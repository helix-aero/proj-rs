-- Written by formal/extract from src/lcc.rs. Do not edit.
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

structure Gen.lcc.Lcc (α : Type) where
  a : α
  ra : α
  e : α
  lam0 : α
  k0 : α
  x0 : α
  y0 : α
  n : α
  rho0 : α
  c : α
deriving Inhabited

def Gen.lcc.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.lcc.msfn {α : Type} [Num α] (sin_phi : α) (cos_phi : α) (es : α) : α :=
  cos_phi / (Num.sqrt ((1.0 : α) - ((es * sin_phi) * sin_phi)))

def Gen.lcc.tsfn {α : Type} [Num α] (phi : α) (sin_phi : α) (e : α) : α :=
  (let cos_phi := Num.cos phi; (Num.exp (e * ((Gen.projmath.atanh (α := α)) (e * sin_phi)))) * (if sin_phi > (0.0 : α) then (cos_phi / ((1.0 : α) + sin_phi)) else (((1.0 : α) - sin_phi) / cos_phi)))

def Gen.lcc.Lcc.from_radians {α : Type} [Num α] (ell : (Gen.ellipsoid.Ellipsoid α)) (lam0 : α) (phi0 : α) (phi1 : α) (phi2 : α) (k0 : α) : (Except Gen.error.ProjectionError (Gen.lcc.Lcc α)) := do
  if (¬ ((Num.isFinite k0) = true)) ∨ (Num.eq k0 (0.0 : α)) then
    throw Gen.error.ProjectionError.InvalidScale
  if (Gen.ellipsoid.Ellipsoid.es' (α := α) ell) > (0.999 : α) then
    throw Gen.error.ProjectionError.DegenerateCone
  let half := (Rs.fracPi2 : α)
  if (Num.abs (phi1 + phi2)) < (Gen.lcc.EPS10 (α := α) : α) then
    throw Gen.error.ProjectionError.InvalidParallel
  let sin_phi := Num.sin phi1
  let cos_phi := Num.cos phi1
  if ((Num.abs cos_phi) < (Gen.lcc.EPS10 (α := α) : α)) ∨ ((Num.abs phi1) ≥ half) then
    throw Gen.error.ProjectionError.InvalidParallel
  if ((Num.abs (Num.cos phi2)) < (Gen.lcc.EPS10 (α := α) : α)) ∨ ((Num.abs phi2) ≥ half) then
    throw Gen.error.ProjectionError.InvalidParallel
  let secant := decide ((Num.abs (phi1 - phi2)) ≥ (Gen.lcc.EPS10 (α := α) : α))
  let mut n := sin_phi
  let m1 := (Gen.lcc.msfn (α := α)) sin_phi cos_phi (Gen.ellipsoid.Ellipsoid.es' (α := α) ell)
  let ml1 := (Gen.lcc.tsfn (α := α)) phi1 sin_phi (Gen.ellipsoid.Ellipsoid.e' (α := α) ell)
  if secant = true then
    let sin_phi2 := Num.sin phi2
    n := Num.ln (m1 / ((Gen.lcc.msfn (α := α)) sin_phi2 (Num.cos phi2) (Gen.ellipsoid.Ellipsoid.es' (α := α) ell)))
    if Num.eq n (0.0 : α) then
      throw Gen.error.ProjectionError.DegenerateCone
    let ml2 := (Gen.lcc.tsfn (α := α)) phi2 sin_phi2 (Gen.ellipsoid.Ellipsoid.e' (α := α) ell)
    let denom := Num.ln (ml1 / ml2)
    if Num.eq denom (0.0 : α) then
      throw Gen.error.ProjectionError.DegenerateCone
    n := n / denom
  let mut rho0 := (m1 * (Num.powf ml1 (-n))) / n
  let c := rho0
  if (Num.abs ((Num.abs phi0) - half)) < (Gen.lcc.EPS10 (α := α) : α) then
    rho0 := (0.0 : α)
  else
    rho0 := rho0 * (Num.powf ((Gen.lcc.tsfn (α := α)) phi0 (Num.sin phi0) (Gen.ellipsoid.Ellipsoid.e' (α := α) ell)) n)
  if (((¬ ((Num.isFinite n) = true)) ∨ (Num.eq n (0.0 : α))) ∨ (¬ ((Num.isFinite rho0) = true))) ∨ (¬ ((Num.isFinite c) = true)) then
    throw Gen.error.ProjectionError.DegenerateCone
  return ({ a := Gen.ellipsoid.Ellipsoid.a' (α := α) ell, ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) ell, e := Gen.ellipsoid.Ellipsoid.e' (α := α) ell, lam0 := lam0, k0 := k0, x0 := (0.0 : α), y0 := (0.0 : α), n := n, rho0 := rho0, c := c } : (Gen.lcc.Lcc α))

def Gen.lcc.Lcc.fwd_unit {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (lam : α) (phi : α) : (Except Gen.error.ProjectionError (α × α)) := do
  let half := (Rs.fracPi2 : α)
  let mut t'1 : α := default
  if (Num.abs ((Num.abs phi) - half)) < (Gen.lcc.EPS10 (α := α) : α) then
    if (phi * self.n) ≤ (0.0 : α) then
      throw Gen.error.ProjectionError.OutsideDomain
    t'1 := (0.0 : α)
  else
    let sin_phi := Num.sin phi
    t'1 := self.c * (Num.powf ((Gen.lcc.tsfn (α := α)) phi sin_phi self.e) self.n)
  let rho := t'1
  let lam_n := lam * self.n
  return (self.k0 * (rho * (Num.sin lam_n)), self.k0 * (self.rho0 - (rho * (Num.cos lam_n))))

def Gen.lcc.sinhpsi2tanphi {α : Type} [Num α] (taup : α) (e : α) : α := Id.run do
  let NUMIT : Int := (5 : Int)
  let rooteps := Num.sqrt (Num.epsilon : α)
  let tol := rooteps / (10.0 : α)
  let tmax := (2.0 : α) / rooteps
  let e2m := (1.0 : α) - (e * e)
  let stol := tol * (Num.max (1.0 : α) (Num.abs taup))
  let mut tau := if (Num.abs taup) > (70.0 : α) then (taup * (Num.exp (e * ((Gen.projmath.atanh (α := α)) e)))) else (taup / e2m)
  if ¬ ((Num.abs tau) < tmax) then
    return tau
  let mut i := NUMIT
  for _ in [0:Rs.loopFuel] do
    if ¬ (i > (0 : Int)) then break
    i := i - (1 : Int)
    let tau1 := Num.sqrt ((1.0 : α) + (tau * tau))
    let sig := (Gen.fmath.sinh (α := α)) (e * ((Gen.projmath.atanh (α := α)) ((e * tau) / tau1)))
    let taupa := ((Num.sqrt ((1.0 : α) + (sig * sig))) * tau) - (sig * tau1)
    let dtau := ((taup - taupa) * ((1.0 : α) + (e2m * (tau * tau)))) / ((e2m * tau1) * (Num.sqrt ((1.0 : α) + (taupa * taupa))))
    tau := tau + dtau
    if ¬ ((Num.abs dtau) ≥ stol) then
      break
  return tau

def Gen.lcc.phi2 {α : Type} [Num α] (ts : α) (e : α) : α :=
  Num.atan ((Gen.lcc.sinhpsi2tanphi (α := α)) ((((1.0 : α) / ts) - ts) / (2.0 : α)) e)

def Gen.lcc.Lcc.inv_unit {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (x : α) (y : α) : (Except Gen.error.ProjectionError (α × α)) := do
  let mut x := x
  let mut y := y
  x := x / self.k0
  y := y / self.k0
  y := self.rho0 - y
  let mut rho := (Gen.fmath.hypot (α := α)) x y
  if Num.eq rho (0.0 : α) then
    let phi := if self.n > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))
    return ((0.0 : α), phi)
  if self.n < (0.0 : α) then
    rho := -rho
    x := -x
    y := -y
  let phi := (Gen.lcc.phi2 (α := α)) (Num.powf (rho / self.c) ((1.0 : α) / self.n)) self.e
  if ¬ ((Num.isFinite phi) = true) then
    throw Gen.error.ProjectionError.OutsideDomain
  return ((Num.atan2 x y) / self.n, phi)

opaque Gen.lcc.Lcc.forward_batch {α : Type} [Num α] (a0 : (Gen.lcc.Lcc α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

opaque Gen.lcc.Lcc.inverse_batch {α : Type} [Num α] (a0 : (Gen.lcc.Lcc α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

structure Gen.lcc.Cone (α : Type) where
  lon0_deg : α
  lat0_deg : α
  lat1_deg : α
  lat2_deg : α
  x0 : α
  y0 : α
  k0 : α
deriving Inhabited

def Gen.lcc.Cone.beq {α : Type} [Num α] (a b : (Gen.lcc.Cone α)) : Bool :=
  (decide (Num.eq a.lon0_deg b.lon0_deg)) && (decide (Num.eq a.lat0_deg b.lat0_deg)) && (decide (Num.eq a.lat1_deg b.lat1_deg)) && (decide (Num.eq a.lat2_deg b.lat2_deg)) && (decide (Num.eq a.x0 b.x0)) && (decide (Num.eq a.y0 b.y0)) && (decide (Num.eq a.k0 b.k0))

def Gen.lcc.Cone.lambert93 {α : Type} [Num α] : (Gen.lcc.Cone α) :=
  ({ lon0_deg := (3.0 : α), lat0_deg := (46.5 : α), lat1_deg := (49.0 : α), lat2_deg := (44.0 : α), x0 := (700000.0 : α), y0 := (6600000.0 : α), k0 := (1.0 : α) } : (Gen.lcc.Cone α))

def Gen.lcc.Lcc.forward_rad {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (lon_rad : α) (lat_rad : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) := do
  if ¬ ((Num.isFinite lon_rad) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let half := (Rs.fracPi2 : α)
  if (¬ ((Num.isFinite lat_rad) = true)) ∨ ((Num.abs lat_rad) > (half + (1.0e-12 : α))) then
    throw (if (Num.isFinite lat_rad) = true then Gen.error.ProjectionError.InvalidLatitude else Gen.error.ProjectionError.NonFinite)
  let phi := Rs.clampF lat_rad (-half) half
  let lam := (Gen.angle.adjlon (α := α)) (((Gen.angle.adjlon (α := α)) lon_rad) - self.lam0)
  let t'1 ← Gen.lcc.Lcc.fwd_unit (α := α) self lam phi
  let (x, y) := t'1
  return ({ east := (self.a * x) + self.x0, north := (self.a * y) + self.y0 } : (Gen.coord.Projected α))

def Gen.lcc.Lcc.forward {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (lon_deg : α) (lat_deg : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) :=
  Gen.lcc.Lcc.forward_rad (α := α) self (Rs.toRadians lon_deg) (Rs.toRadians lat_deg)

def Gen.lcc.Lcc.inverse {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (xy : (Gen.coord.Projected α)) : (Except Gen.error.ProjectionError (Gen.coord.Geographic α)) := do
  if ¬ ((Gen.coord.Projected.is_finite (α := α) xy) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let t'1 ← Gen.lcc.Lcc.inv_unit (α := α) self ((xy.east - self.x0) * self.ra) ((xy.north - self.y0) * self.ra)
  let (lam, phi) := t'1
  return ({ lon_deg := Rs.toDegrees ((Gen.angle.adjlon (α := α)) (lam + self.lam0)), lat_deg := Rs.toDegrees phi } : (Gen.coord.Geographic α))

def Gen.lcc.Lcc.try_new {α : Type} [Num α] (ell : (Gen.ellipsoid.Ellipsoid α)) (cone : (Gen.lcc.Cone α)) : (Except Gen.error.ProjectionError (Gen.lcc.Lcc α)) := do
  let { lon0_deg := lon0_deg, lat0_deg := lat0_deg, lat1_deg := lat1_deg, lat2_deg := lat2_deg, x0 := x0, y0 := y0, k0 := k0 } := cone
  if ¬ ((#[lon0_deg, lat0_deg, lat1_deg, lat2_deg, x0, y0].all (fun (v : α) => Num.isFinite v)) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let t'1 ← (Gen.lcc.Lcc.from_radians (α := α)) ell (Rs.toRadians lon0_deg) (Rs.toRadians lat0_deg) (Rs.toRadians lat1_deg) (Rs.toRadians lat2_deg) k0
  let mut lcc := t'1
  lcc := ({ lcc with x0 := x0 } : (Gen.lcc.Lcc α))
  lcc := ({ lcc with y0 := y0 } : (Gen.lcc.Lcc α))
  return lcc

def Gen.lcc.Lcc.lambert93 {α : Type} [Num α] : (Gen.lcc.Lcc α) :=
  ((Gen.lcc.Lcc.try_new (α := α)) (Gen.ellipsoid.Ellipsoid.grs80 (α := α)) (Gen.lcc.Cone.lambert93 (α := α))).toOption.getD default

end ProjModel
