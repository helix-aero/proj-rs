-- Written by formal/extract from src/projections/spheroid.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.spheroid.Geoc (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

@[nospecialize] def Gen.projections.spheroid.Geoc.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.spheroid.Geoc α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.projections.spheroid.nan_plane {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.spheroid.Geoc.forward {α : Type} [Num α] (self : (Gen.projections.spheroid.Geoc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return (Gen.projections.spheroid.nan_plane (α := α)) coord
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let phi'2 := (Gen.engine.geographic_to_geocentric (α := α)) phi (Gen.ellipsoid.Ellipsoid.one_es (α := α) self.frame.earth)
  return ({ x := (Gen.engine.wrap_longitude (α := α)) self.frame.lon_wrap lam, y := phi'2, z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.spheroid.Geoc.input_kind {α : Type} [Num α] (self : (Gen.projections.spheroid.Geoc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.spheroid.Geoc.inverse {α : Type} [Num α] (self : (Gen.projections.spheroid.Geoc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return (Gen.projections.spheroid.nan_plane (α := α)) coord
  let mut phi := (Gen.engine.geocentric_to_geographic (α := α)) coord.y (Gen.ellipsoid.Ellipsoid.one_es (α := α) self.frame.earth)
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi self.frame.factor_one_es
  let mut lam := (coord.x + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.spheroid.Geoc.output_kind {α : Type} [Num α] (self : (Gen.projections.spheroid.Geoc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

end ProjModel
