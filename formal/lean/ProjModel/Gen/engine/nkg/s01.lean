-- Written by formal/extract from src/projections/nkg.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.nkg.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.error
import ProjModel.Gen.helmert

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.engine.nkg.helmert_at {α : Type} [Num α] (shift : (Gen.engine.nkg.Shift α)) (t : α) : (Except Gen.engine.TransformError (Gen.helmert.Helmert α)) := do
  let t_obs := if (((Gen.engine.nkg.Shift.rated (α := α) shift) = true) ∧ ((Num.isFinite t) = true)) ∧ (¬ Num.eq t (0.0 : α)) then t else shift.epoch
  let dt := t_obs - shift.epoch
  let scale := shift.scale + (shift.ds * dt)
  let params := ({ translation_x := shift.tx + (shift.dx * dt), translation_y := shift.ty + (shift.dy * dt), translation_z := shift.tz + (shift.dz * dt), rotation_x_arcsec := shift.rx + (shift.drx * dt), rotation_y_arcsec := shift.ry + (shift.dry * dt), rotation_z_arcsec := shift.rz + (shift.drz * dt), scale_ppm := scale, convention := shift.convention } : (Gen.helmert.HelmertParams α))
  if (((((((scale ≤ (-1.0e6 : α)) ∨ (¬ ((Num.isFinite params.translation_x) = true))) ∨ (¬ ((Num.isFinite params.translation_y) = true))) ∨ (¬ ((Num.isFinite params.translation_z) = true))) ∨ (¬ ((Num.isFinite params.rotation_x_arcsec) = true))) ∨ (¬ ((Num.isFinite params.rotation_y_arcsec) = true))) ∨ (¬ ((Num.isFinite params.rotation_z_arcsec) = true))) ∨ (¬ ((Num.isFinite params.scale_ppm) = true)) then
    throw Gen.engine.TransformError.InvalidCoord
  Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.TransformError.NonFinite) ((Gen.helmert.Helmert.try_new (α := α)) params)

def Gen.engine.nkg.apply_shift {α : Type} [Num α] (shift : (Gen.engine.nkg.Shift α)) (coord : (Gen.engine.Coord α)) (direction : Gen.engine.nkg.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.nkg.helmert_at (α := α)) shift coord.t
  let helmert := t'1
  let (x, y, z) := match direction with | Gen.engine.nkg.Direction.Forward => Gen.helmert.Helmert.apply (α := α) helmert coord.x coord.y coord.z | Gen.engine.nkg.Direction.Inverse => Gen.helmert.Helmert.apply_inverse (α := α) helmert coord.x coord.y coord.z
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

opaque Gen.engine.nkg.load {α : Type} [Num α] (a0 : String) : (Except Gen.engine.CreateError (Gen.engine.nkg.Found α))

def Gen.engine.nkg.unused_frame {α : Type} [Num α] : (Gen.engine.Frame α) :=
  ({ earth := Gen.ellipsoid.Ellipsoid.grs80 (α := α), factor_es := Gen.ellipsoid.Ellipsoid.es' (α := α) (Gen.ellipsoid.Ellipsoid.grs80 (α := α)), factor_one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) (Gen.ellipsoid.Ellipsoid.grs80 (α := α)), lam0 := (0.0 : α), phi0 := (0.0 : α), x0 := (0.0 : α), y0 := (0.0 : α), z0 := (0.0 : α), k0 := (1.0 : α), to_meter := (1.0 : α), fr_meter := (1.0 : α), vto_meter := (1.0 : α), vfr_meter := (1.0 : α), over := false, geoc := false, from_greenwich := (0.0 : α), lon_wrap := none } : (Gen.engine.Frame α))

end ProjModel
