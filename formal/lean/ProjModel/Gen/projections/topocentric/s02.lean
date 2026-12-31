-- Written by formal/extract from src/projections/topocentric.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.errno
import ProjModel.Gen.projections.topocentric.s00
import ProjModel.Gen.projections.topocentric.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.topocentric.Topo.toStep {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.topocentric.Topo.forward (α := α) self, inverse := Gen.projections.topocentric.Topo.inverse (α := α) self, input_kind := Gen.projections.topocentric.Topo.input_kind (α := α) self, output_kind := Gen.projections.topocentric.Topo.output_kind (α := α) self, distance_ellipsoid := Gen.projections.topocentric.Topo.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.topocentric.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "topocentric" then
    return none
  let has_x := Gen.engine.Params.flag (α := α) params "X_0"
  let has_y := Gen.engine.Params.flag (α := α) params "Y_0"
  let has_z := Gen.engine.Params.flag (α := α) params "Z_0"
  let has_lon := Gen.engine.Params.flag (α := α) params "lon_0"
  let has_lat := Gen.engine.Params.flag (α := α) params "lat_0"
  let has_h := Gen.engine.Params.flag (α := α) params "h_0"
  if (¬ (has_x = true)) ∧ (¬ (has_lon = true)) then
    throw ((Gen.engine.CreateError.missing (α := α)) "missing X_0 or lon_0")
  if (((has_x = true) ∨ (has_y = true)) ∨ (has_z = true)) ∧ (((has_lon = true) ∨ (has_lat = true)) ∨ (has_h = true)) then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS (α := α) : Int) "(X_0,Y_0,Z_0) and (lon_0,lat_0,h_0) are mutually exclusive")
  if (has_x = true) ∧ ((¬ (has_y = true)) ∨ (¬ (has_z = true))) then
    throw ((Gen.engine.CreateError.missing (α := α)) "missing Y_0 and/or Z_0")
  if (has_lon = true) ∧ (¬ (has_lat = true)) then
    throw ((Gen.engine.CreateError.missing (α := α)) "missing lat_0")
  let mut t'1 : (α × α × α × α × α) := default
  if has_x = true then
    let t'2 ← Gen.engine.Params.number (α := α) params "X_0"
    let x0 := t'2.getD (0.0 : α)
    let t'3 ← Gen.engine.Params.number (α := α) params "Y_0"
    let y0 := t'3.getD (0.0 : α)
    let t'4 ← Gen.engine.Params.number (α := α) params "Z_0"
    let z0 := t'4.getD (0.0 : α)
    let (lam, phi, _) := (Gen.engine.cartesian_to_geodetic (α := α)) frame.earth x0 y0 z0
    t'1 := (x0, y0, z0, lam, phi)
  else
    let t'5 ← Gen.engine.Params.number (α := α) params "h_0"
    let height := t'5.getD (0.0 : α)
    let (x0, y0, z0) := (Gen.engine.geodetic_to_cartesian (α := α)) frame.earth frame.lam0 frame.phi0 height
    t'1 := (x0, y0, z0, frame.lam0, frame.phi0)
  let (x0, y0, z0, lam, phi) := t'1
  return some (Gen.projections.topocentric.Topo.toStep (α := α) ({ x0 := x0, y0 := y0, z0 := z0, sinphi := Num.sin phi, cosphi := Num.cos phi, sinlam := Num.sin lam, coslam := Num.cos lam } : (Gen.projections.topocentric.Topo α)))

end ProjModel
