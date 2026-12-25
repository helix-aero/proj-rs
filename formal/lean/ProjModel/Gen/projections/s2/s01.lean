-- Written by formal/extract from src/projections/s2.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.s2.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.s2.S2 (α : Type) where
  frame : (Gen.engine.Frame α)
  face : Int
  uv : Gen.projections.s2.Uv
deriving Inhabited

@[nospecialize] def Gen.projections.s2.S2.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.projections.s2.S2.prepare {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lon := lon
  let mut lat := lat
  if (¬ ((Num.isFinite lon) = true)) ∨ (¬ ((Num.isFinite lat) = true)) then
    throw Gen.engine.TransformError.NonFinite
  if (Num.abs lat) > (Rs.fracPi2 : α) then
    if lat > (0.0 : α) then
      if (lat - (Rs.fracPi2 : α)) > (Gen.projections.s2.EPS_LAT (α := α) : α) then
        throw Gen.engine.TransformError.InvalidCoord
      lat := (Rs.fracPi2 : α)
    else
      if (lat - (Rs.fracPi2 : α)) < (-(Gen.projections.s2.EPS_LAT (α := α) : α)) then
        throw Gen.engine.TransformError.InvalidCoord
      else
        lat := -(Rs.fracPi2 : α)
  if self.frame.geoc = true then
    lat := (Gen.projections.s2.geocentric_latitude (α := α)) lat (Gen.ellipsoid.Ellipsoid.one_es (α := α) self.frame.earth)
  if ¬ (self.frame.over = true) then
    lon := (Gen.angle.adjlon (α := α)) lon
  return (lon, lat)

@[nospecialize] def Gen.projections.s2.S2.sphere_latitude {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (phi : α) : α :=
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth) (0.0 : α) then phi else (let ratio := (Gen.ellipsoid.Ellipsoid.b (α := α) self.frame.earth) / (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth); Num.atan ((ratio * ratio) * (Num.tan phi)))

@[nospecialize] def Gen.projections.s2.S2.forward {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← Gen.projections.s2.S2.prepare (α := α) self coord.x coord.y
  let (lon, lat) := t'1
  let lat'2 := Gen.projections.s2.S2.sphere_latitude (α := α) self lat
  let (u, v) := (Gen.projections.s2.xyz_to_face_uv (α := α)) self.face ((Num.cos lat'2) * (Num.cos lon)) ((Num.cos lat'2) * (Num.sin lon)) (Num.sin lat'2)
  let s := (Gen.projections.s2.uv_to_st (α := α)) u self.uv
  let t := (Gen.projections.s2.uv_to_st (α := α)) v self.uv
  return ({ x := self.frame.fr_meter * (s + self.frame.x0), y := self.frame.fr_meter * (t + self.frame.y0), z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.s2.S2.input_kind {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.s2.S2.geodetic_latitude {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (phi : α) : α := Id.run do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth) (0.0 : α) then
    return phi
  let negative := decide (phi < (0.0 : α))
  let tanphi := Num.tan phi
  let ratio := (Gen.ellipsoid.Ellipsoid.b (α := α) self.frame.earth) / (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth)
  let xa := (Gen.ellipsoid.Ellipsoid.b (α := α) self.frame.earth) / (Num.sqrt ((tanphi * tanphi) + (ratio * ratio)))
  let mut phi'1 := Num.atan ((Num.sqrt (((Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth) * (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth)) - (xa * xa))) / (ratio * xa))
  if negative = true then
    phi'1 := -phi'1
  return phi'1

@[nospecialize] def Gen.projections.s2.S2.unit_inverse {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x'1, y'2, z) := (Gen.projections.s2.face_uv_to_xyz (α := α)) self.face ((Gen.projections.s2.st_to_uv (α := α)) x self.uv) ((Gen.projections.s2.st_to_uv (α := α)) y self.uv); let phi := Gen.projections.s2.S2.geodetic_latitude (α := α) self ((Num.acos (-z)) - (Rs.fracPi2 : α)); .ok (Num.atan2 y'2 x'1, phi))

@[nospecialize] def Gen.projections.s2.S2.inverse {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let s := (self.frame.to_meter * coord.x) - self.frame.x0
  let t := (self.frame.to_meter * coord.y) - self.frame.y0
  let t'1 ← Gen.projections.s2.S2.unit_inverse (α := α) self s t
  let (lam, phi) := t'1
  let mut phi := phi
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi (Gen.ellipsoid.Ellipsoid.one_es (α := α) self.frame.earth)
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.s2.S2.output_kind {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

@[nospecialize] def Gen.projections.s2.S2.lam0 {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : α :=
  self.frame.lam0

@[nospecialize] def Gen.projections.s2.S2.unit_forward {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let lat := Gen.projections.s2.S2.sphere_latitude (α := α) self phi; let (u, v) := (Gen.projections.s2.xyz_to_face_uv (α := α)) self.face ((Num.cos lat) * (Num.cos lam)) ((Num.cos lat) * (Num.sin lam)) (Num.sin lat); .ok ((Gen.projections.s2.uv_to_st (α := α)) u self.uv, (Gen.projections.s2.uv_to_st (α := α)) v self.uv))

@[nospecialize] def Gen.projections.s2.S2.toUnitForward {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : (Gen.engine.UnitForward α) :=
  let base : (Gen.engine.UnitForward α) := { (default : (Gen.engine.UnitForward α)) with lam0 := Gen.projections.s2.S2.lam0 (α := α) self, unit_forward := Gen.projections.s2.S2.unit_forward (α := α) self, unit_inverse := Gen.projections.s2.S2.unit_inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.s2.S2.unit_projection {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : (Option (Gen.engine.UnitProjection α)) :=
  some ({ frame := self.frame, forward := Gen.projections.s2.S2.toUnitForward (α := α) self } : (Gen.engine.UnitProjection α))

end ProjModel
