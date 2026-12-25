-- Written by formal/extract from src/merc.rs. Do not edit.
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

inductive Gen.merc.Model (α : Type) where
  | Sphere
  | Ellipsoid (e : α)
deriving Inhabited

structure Gen.merc.Mercator (α : Type) where
  a : α
  k0 : α
  lam0 : α
  x0 : α
  y0 : α
  model : (Gen.merc.Model α)
deriving Inhabited

@[nospecialize] def Gen.merc.Mercator.try_sphere {α : Type} [Num α] (radius : α) (lon0_deg : α) (k0 : α) (x0 : α) (y0 : α) : (Except Gen.error.ProjectionError (Gen.merc.Mercator α)) := do
  if (¬ ((Num.isFinite radius) = true)) ∨ (radius ≤ (0.0 : α)) then
    throw Gen.error.ProjectionError.NonFinite
  if ¬ ((#[lon0_deg, x0, y0].all (fun (value : α) => Num.isFinite value)) = true) then
    throw Gen.error.ProjectionError.NonFinite
  if (¬ ((Num.isFinite k0) = true)) ∨ (Num.eq k0 (0.0 : α)) then
    throw Gen.error.ProjectionError.InvalidScale
  return ({ a := radius, k0 := k0, lam0 := Rs.toRadians lon0_deg, x0 := x0, y0 := y0, model := Gen.merc.Model.Sphere } : (Gen.merc.Mercator α))

@[nospecialize] def Gen.merc.Mercator.fwd_unit {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (lam : α) (phi : α) : (α × α) :=
  (let y := match self.model with | Gen.merc.Model.Sphere => Num.asinh (Num.tan phi) | Gen.merc.Model.Ellipsoid e => (let sphi := Num.sin phi; (Num.asinh (sphi / (Num.cos phi))) - (e * ((Gen.projmath.atanh (α := α)) (e * sphi)))); (self.k0 * lam, self.k0 * y))

@[nospecialize] def Gen.merc.Mercator.inv_unit {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (x : α) (y : α) : (Except Gen.error.ProjectionError (α × α)) := do
  let lam := x / self.k0
  let north := y / self.k0
  let mut t'1 : α := default
  match self.model with
  | Gen.merc.Model.Sphere =>
    t'1 := Num.atan (Num.sinh north)
  | Gen.merc.Model.Ellipsoid e =>
    let t'4 ← Except.mapError (fun (() : Unit) => Gen.error.ProjectionError.OutsideDomain) ((Gen.projmath.sinhpsi2tanphi (α := α)) (Num.sinh north) e)
    t'1 := Num.atan t'4
  let phi := t'1
  return (lam, phi)

@[nospecialize] def Gen.merc.Mercator.try_ellipsoid {α : Type} [Num α] (ell : (Gen.ellipsoid.Ellipsoid α)) (lon0_deg : α) (k0 : α) (x0 : α) (y0 : α) : (Except Gen.error.ProjectionError (Gen.merc.Mercator α)) := do
  if ¬ ((#[lon0_deg, x0, y0].all (fun (v : α) => Num.isFinite v)) = true) then
    throw Gen.error.ProjectionError.NonFinite
  if (¬ ((Num.isFinite k0) = true)) ∨ (Num.eq k0 (0.0 : α)) then
    throw Gen.error.ProjectionError.InvalidScale
  return ({ a := Gen.ellipsoid.Ellipsoid.a' (α := α) ell, k0 := k0, lam0 := Rs.toRadians lon0_deg, x0 := x0, y0 := y0, model := Gen.merc.Model.Ellipsoid (Gen.ellipsoid.Ellipsoid.e' (α := α) ell) } : (Gen.merc.Mercator α))

@[noinline, nospecialize] def Gen.merc.Mercator.forward_batch.hit {α : Type} [Num α] (a0 : (Gen.merc.Mercator α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α)) :=
  dbgTrace "opaque merc::Mercator::forward_batch" fun _ => default
@[implemented_by Gen.merc.Mercator.forward_batch.hit] opaque Gen.merc.Mercator.forward_batch {α : Type} [Num α] (a0 : (Gen.merc.Mercator α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

@[noinline, nospecialize] def Gen.merc.Mercator.inverse_batch.hit {α : Type} [Num α] (a0 : (Gen.merc.Mercator α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α)) :=
  dbgTrace "opaque merc::Mercator::inverse_batch" fun _ => default
@[implemented_by Gen.merc.Mercator.inverse_batch.hit] opaque Gen.merc.Mercator.inverse_batch {α : Type} [Num α] (a0 : (Gen.merc.Mercator α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

@[nospecialize] def Gen.merc.Mercator.project {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (lam : α) (lat_rad : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) := do
  let half := (Rs.fracPi2 : α)
  if (¬ ((Num.isFinite lat_rad) = true)) ∨ ((Num.abs lat_rad) > (half + (1.0e-12 : α))) then
    throw (if (Num.isFinite lat_rad) = true then Gen.error.ProjectionError.InvalidLatitude else Gen.error.ProjectionError.NonFinite)
  let phi := Rs.clampF lat_rad (-half) half
  let (x, y) := Gen.merc.Mercator.fwd_unit (α := α) self lam phi
  if (¬ ((Num.isFinite x) = true)) ∨ (¬ ((Num.isFinite y) = true)) then
    throw Gen.error.ProjectionError.OutsideDomain
  return ({ east := (self.a * x) + self.x0, north := (self.a * y) + self.y0 } : (Gen.coord.Projected α))

@[nospecialize] def Gen.merc.Mercator.forward_rad {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (lon_rad : α) (lat_rad : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) := do
  if ¬ ((Num.isFinite lon_rad) = true) then
    throw Gen.error.ProjectionError.NonFinite
  Gen.merc.Mercator.project (α := α) self ((Gen.angle.adjlon (α := α)) (((Gen.angle.adjlon (α := α)) lon_rad) - self.lam0)) lat_rad

@[nospecialize] def Gen.merc.Mercator.forward {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (lon_deg : α) (lat_deg : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) :=
  Gen.merc.Mercator.forward_rad (α := α) self (Rs.toRadians lon_deg) (Rs.toRadians lat_deg)

@[noinline, nospecialize] def Gen.merc.Mercator.forward_rad_batch.hit {α : Type} [Num α] (a0 : (Gen.merc.Mercator α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α)) :=
  dbgTrace "opaque merc::Mercator::forward_rad_batch" fun _ => default
@[implemented_by Gen.merc.Mercator.forward_rad_batch.hit] opaque Gen.merc.Mercator.forward_rad_batch {α : Type} [Num α] (a0 : (Gen.merc.Mercator α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

@[nospecialize] def Gen.merc.Mercator.forward_rad_over {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (lon_rad : α) (lat_rad : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) := do
  if ¬ ((Num.isFinite lon_rad) = true) then
    throw Gen.error.ProjectionError.NonFinite
  Gen.merc.Mercator.project (α := α) self (lon_rad - self.lam0) lat_rad

@[nospecialize] def Gen.merc.Mercator.inverse {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (xy : (Gen.coord.Projected α)) : (Except Gen.error.ProjectionError (Gen.coord.Geographic α)) := do
  if ¬ ((Gen.coord.Projected.is_finite (α := α) xy) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let t'1 ← Gen.merc.Mercator.inv_unit (α := α) self ((xy.east - self.x0) / self.a) ((xy.north - self.y0) / self.a)
  let (lam, phi) := t'1
  return ({ lon_deg := Rs.toDegrees ((Gen.angle.adjlon (α := α)) (lam + self.lam0)), lat_deg := Rs.toDegrees phi } : (Gen.coord.Geographic α))

@[nospecialize] def Gen.merc.Mercator.inverse_over {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (xy : (Gen.coord.Projected α)) : (Except Gen.error.ProjectionError (Gen.coord.Geographic α)) := do
  if ¬ ((Gen.coord.Projected.is_finite (α := α) xy) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let t'1 ← Gen.merc.Mercator.inv_unit (α := α) self ((xy.east - self.x0) / self.a) ((xy.north - self.y0) / self.a)
  let (lam, phi) := t'1
  return ({ lon_deg := Rs.toDegrees (lam + self.lam0), lat_deg := Rs.toDegrees phi } : (Gen.coord.Geographic α))

@[noinline, nospecialize] def Gen.merc.Mercator.inverse_unit_batch.hit {α : Type} [Num α] (a0 : (Gen.merc.Mercator α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α)) :=
  dbgTrace "opaque merc::Mercator::inverse_unit_batch" fun _ => default
@[implemented_by Gen.merc.Mercator.inverse_unit_batch.hit] opaque Gen.merc.Mercator.inverse_unit_batch {α : Type} [Num α] (a0 : (Gen.merc.Mercator α)) (a1 : (Array α)) (a2 : (Array α)) (a3 : (Array α)) (a4 : (Array α)) : ((Array α) × (Array α))

@[nospecialize] def Gen.merc.WEB_RADIUS {α : Type} [Num α] : α :=
  (6378137.0 : α)

@[nospecialize] def Gen.merc.Mercator.web {α : Type} [Num α] : (Gen.merc.Mercator α) :=
  ({ a := (Gen.merc.WEB_RADIUS (α := α) : α), k0 := (1.0 : α), lam0 := (0.0 : α), x0 := (0.0 : α), y0 := (0.0 : α), model := Gen.merc.Model.Sphere } : (Gen.merc.Mercator α))

end ProjModel
