-- Written by formal/extract from src/tmerc_approx.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.coord
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.tmerc_approx.ApproxTmerc (α : Type) where
  a : α
  ra : α
  k0 : α
  lam0 : α
  x0 : α
  y0 : α
  es : α
  esp : α
  ml0 : α
  meridian : (Gen.projmath.Meridian α)
deriving Inhabited

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.from_radians {α : Type} [Num α] (ell : (Gen.ellipsoid.Ellipsoid α)) (lam0 : α) (phi0 : α) (k0 : α) (x0 : α) (y0 : α) : (Gen.tmerc_approx.ApproxTmerc α) :=
  (let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) ell); ({ a := Gen.ellipsoid.Ellipsoid.a' (α := α) ell, ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) ell, k0 := k0, lam0 := lam0, x0 := x0, y0 := y0, es := Gen.ellipsoid.Ellipsoid.es' (α := α) ell, esp := Gen.ellipsoid.Ellipsoid.e2s (α := α) ell, ml0 := Gen.projmath.Meridian.forward (α := α) meridian phi0, meridian := meridian } : (Gen.tmerc_approx.ApproxTmerc α)))

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.try_new {α : Type} [Num α] (ell : (Gen.ellipsoid.Ellipsoid α)) (lon0_deg : α) (lat0_deg : α) (k0 : α) (x0 : α) (y0 : α) : (Except Gen.error.ProjectionError (Gen.tmerc_approx.ApproxTmerc α)) := do
  if (((¬ ((Num.isFinite lon0_deg) = true)) ∨ (¬ ((Num.isFinite lat0_deg) = true))) ∨ (¬ ((Num.isFinite x0) = true))) ∨ (¬ ((Num.isFinite y0) = true)) then
    throw Gen.error.ProjectionError.NonFinite
  if (¬ ((Num.isFinite k0) = true)) ∨ (k0 ≤ (0.0 : α)) then
    throw Gen.error.ProjectionError.InvalidScale
  return (Gen.tmerc_approx.ApproxTmerc.from_radians (α := α)) ell (Rs.toRadians lon0_deg) (Rs.toRadians lat0_deg) k0 x0 y0

@[nospecialize] def Gen.tmerc_approx.FC1 {α : Type} [Num α] : α :=
  (1.0 : α)

@[nospecialize] def Gen.tmerc_approx.FC2 {α : Type} [Num α] : α :=
  (0.5 : α)

@[nospecialize] def Gen.tmerc_approx.FC3 {α : Type} [Num α] : α :=
  (0.16666666666666666666 : α)

@[nospecialize] def Gen.tmerc_approx.FC4 {α : Type} [Num α] : α :=
  (0.08333333333333333333 : α)

@[nospecialize] def Gen.tmerc_approx.FC5 {α : Type} [Num α] : α :=
  (0.05 : α)

@[nospecialize] def Gen.tmerc_approx.FC6 {α : Type} [Num α] : α :=
  (0.03333333333333333333 : α)

@[nospecialize] def Gen.tmerc_approx.FC7 {α : Type} [Num α] : α :=
  (0.02380952380952380952 : α)

@[nospecialize] def Gen.tmerc_approx.FC8 {α : Type} [Num α] : α :=
  (0.01785714285714285714 : α)

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.fwd_unit {α : Type} [Num α] (self : (Gen.tmerc_approx.ApproxTmerc α)) (lam : α) (phi : α) : (Except Gen.error.ProjectionError (α × α)) := do
  if (lam < (-(Rs.fracPi2 : α))) ∨ (lam > (Rs.fracPi2 : α)) then
    throw Gen.error.ProjectionError.OutsideDomain
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let t := if (Num.abs cosphi) > (1.0e-10 : α) then (sinphi / cosphi) else (0.0 : α)
  let t2 := t * t
  let als := (let al := cosphi * lam; al * al)
  let al := (cosphi * lam) / (Num.sqrt ((1.0 : α) - ((self.es * sinphi) * sinphi)))
  let n := (self.esp * cosphi) * cosphi
  let x_poly := (61.0 : α) + (t2 * ((t2 * ((179.0 : α) - t2)) - (479.0 : α)))
  let x_mid := (((5.0 : α) + (t2 * (t2 - (18.0 : α)))) + (n * ((14.0 : α) - ((58.0 : α) * t2)))) + (((Gen.tmerc_approx.FC7 (α := α) : α) * als) * x_poly)
  let x := (self.k0 * al) * ((Gen.tmerc_approx.FC1 (α := α) : α) + (((Gen.tmerc_approx.FC3 (α := α) : α) * als) * ((((1.0 : α) - t2) + n) + (((Gen.tmerc_approx.FC5 (α := α) : α) * als) * x_mid))))
  let y_poly := (1385.0 : α) + (t2 * ((t2 * ((543.0 : α) - t2)) - (3111.0 : α)))
  let y_mid := (((61.0 : α) + (t2 * (t2 - (58.0 : α)))) + (n * ((270.0 : α) - ((330.0 : α) * t2)))) + (((Gen.tmerc_approx.FC8 (α := α) : α) * als) * y_poly)
  let y_inner := (((5.0 : α) - t2) + (n * ((9.0 : α) + ((4.0 : α) * n)))) + (((Gen.tmerc_approx.FC6 (α := α) : α) * als) * y_mid)
  let y := self.k0 * (((Gen.projmath.Meridian.forward (α := α) self.meridian phi) - self.ml0) + ((((sinphi * al) * lam) * (Gen.tmerc_approx.FC2 (α := α) : α)) * ((1.0 : α) + (((Gen.tmerc_approx.FC4 (α := α) : α) * als) * y_inner))))
  return (x, y)

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.inv_unit {α : Type} [Num α] (self : (Gen.tmerc_approx.ApproxTmerc α)) (x : α) (y : α) : (α × α) := Id.run do
  let mut phi := Gen.projmath.Meridian.inverse (α := α) self.meridian (self.ml0 + (y / self.k0))
  if (Num.abs phi) ≥ (Rs.fracPi2 : α) then
    return ((0.0 : α), if y < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α))
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let t := if (Num.abs cosphi) > (1.0e-10 : α) then (sinphi / cosphi) else (0.0 : α)
  let t2 := t * t
  let n := (self.esp * cosphi) * cosphi
  let con := (1.0 : α) - ((self.es * sinphi) * sinphi)
  let d := (x * (Num.sqrt con)) / self.k0
  let ds := d * d
  let phi_poly := (1385.0 : α) + (t2 * ((3633.0 : α) + (t2 * ((4095.0 : α) + ((1575.0 : α) * t2)))))
  let phi_mid := (((61.0 : α) + (t2 * (((90.0 : α) - ((252.0 : α) * n)) + (t2 * ((45.0 : α) - ((90.0 : α) * n)))))) + ((46.0 : α) * n)) - ((ds * (Gen.tmerc_approx.FC8 (α := α) : α)) * phi_poly)
  let phi_inner := (((5.0 : α) + (t2 * ((3.0 : α) - ((9.0 : α) * n)))) + (n * ((1.0 : α) - ((4.0 : α) * n)))) - ((ds * (Gen.tmerc_approx.FC6 (α := α) : α)) * phi_mid)
  phi := phi - (((((con * t) * ds) / ((1.0 : α) - self.es)) * (Gen.tmerc_approx.FC2 (α := α) : α)) * ((1.0 : α) - ((ds * (Gen.tmerc_approx.FC4 (α := α) : α)) * phi_inner)))
  let lam_poly := (61.0 : α) + (t2 * ((662.0 : α) + (t2 * ((1320.0 : α) + ((720.0 : α) * t2)))))
  let lam_mid := (((5.0 : α) + (t2 * (((28.0 : α) + ((24.0 : α) * t2)) + ((8.0 : α) * n)))) + ((6.0 : α) * n)) - ((ds * (Gen.tmerc_approx.FC7 (α := α) : α)) * lam_poly)
  let lam := (d * ((Gen.tmerc_approx.FC1 (α := α) : α) - ((ds * (Gen.tmerc_approx.FC3 (α := α) : α)) * ((((1.0 : α) + ((2.0 : α) * t2)) + n) - ((ds * (Gen.tmerc_approx.FC5 (α := α) : α)) * lam_mid))))) / cosphi
  return (lam, phi)

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.forward {α : Type} [Num α] (self : (Gen.tmerc_approx.ApproxTmerc α)) (lon_rad : α) (lat_rad : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) := do
  if (¬ ((Num.isFinite lon_rad) = true)) ∨ (¬ ((Num.isFinite lat_rad) = true)) then
    throw Gen.error.ProjectionError.NonFinite
  let phi := Rs.clampF lat_rad (-(Rs.fracPi2 : α)) (Rs.fracPi2 : α)
  let lam := (Gen.angle.adjlon (α := α)) (((Gen.angle.adjlon (α := α)) lon_rad) - self.lam0)
  let t'1 ← Gen.tmerc_approx.ApproxTmerc.fwd_unit (α := α) self lam phi
  let (x, y) := t'1
  return ({ east := (self.a * x) + self.x0, north := (self.a * y) + self.y0 } : (Gen.coord.Projected α))

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.inverse {α : Type} [Num α] (self : (Gen.tmerc_approx.ApproxTmerc α)) (xy : (Gen.coord.Projected α)) : (Except Gen.error.ProjectionError (Gen.coord.Geographic α)) := do
  if ¬ ((Gen.coord.Projected.is_finite (α := α) xy) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let (lam, phi) := Gen.tmerc_approx.ApproxTmerc.inv_unit (α := α) self ((xy.east - self.x0) * self.ra) ((xy.north - self.y0) * self.ra)
  return ({ lon_deg := Rs.toDegrees ((Gen.angle.adjlon (α := α)) (lam + self.lam0)), lat_deg := Rs.toDegrees phi } : (Gen.coord.Geographic α))

end ProjModel
