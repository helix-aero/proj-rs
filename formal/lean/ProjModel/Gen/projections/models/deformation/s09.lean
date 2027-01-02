-- Written by formal/extract from src/projections/models/deformation.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.models.deformation.s00
import ProjModel.Gen.projections.models.deformation.s01
import ProjModel.Gen.projections.models.deformation.s07
import ProjModel.Gen.projections.models.deformation_generic.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.deformation.Deformation.shift {α : Type} [Num α] (self : (Gen.projections.models.deformation.Deformation α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (α × α × α)) := do
  let (lam, phi, _) := (Gen.engine.cartesian_to_geodetic (α := α)) self.earth coord.x coord.y coord.z
  let mut t'1 : (α × α × α) := default
  match self.grids with
  | Gen.projections.models.deformation.Grids.Generic sets =>
    let t'3 ← (Gen.projections.models.deformation_generic.sample (α := α)) sets lam phi
    t'1 := t'3
  | Gen.projections.models.deformation.Grids.Split horizontal vertical =>
    let t'5 ← (Gen.projections.models.deformation.sample_horizontal (α := α)) horizontal lam phi
    let (east, north) := t'5
    let t'6 ← (Gen.projections.models.deformation.sample_vertical (α := α)) vertical lam phi
    let up := t'6
    t'1 := (east, north, up)
  let (east, north, up) := t'1
  let east'7 := east / (1000.0 : α)
  let north'8 := north / (1000.0 : α)
  let up'9 := up / (1000.0 : α)
  return (Gen.projections.models.deformation.enu_to_geocentric (α := α)) lam phi east'7 north'8 up'9

@[nospecialize] def Gen.projections.models.deformation.Deformation.forward {α : Type} [Num α] (self : (Gen.projections.models.deformation.Deformation α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.projections.models.deformation.Deformation.delta_t (α := α) self coord.t
  let dt := t'1
  let t'2 ← Gen.projections.models.deformation.Deformation.shift (α := α) self coord
  let shift := t'2
  return ({ x := coord.x + (dt * shift.1), y := coord.y + (dt * shift.2.1), z := coord.z + (dt * shift.2.2), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.models.deformation.reverse {α : Type} [Num α] (step : (Gen.projections.models.deformation.Deformation α)) (input : (Gen.engine.Coord α)) (dt : α) : (Except Gen.engine.TransformError (α × α × α)) := do
  let t'1 ← Gen.projections.models.deformation.Deformation.shift (α := α) step input
  let delta := t'1
  let mut x := input.x - (dt * delta.1)
  let mut y := input.y - (dt * delta.2.1)
  let mut z := input.z - (dt * delta.2.2)
  let mut left := (10 : Int)
  for _ in [0:Rs.loopFuel] do
    let at' := ({ x := x, y := y, z := z, t := input.t } : (Gen.engine.Coord α))
    let t'2 ← Gen.projections.models.deformation.Deformation.shift (α := α) step at'
    let delta'3 := t'2
    let dif_x := (x + (dt * delta'3.1)) - input.x
    let dif_y := (y + (dt * delta'3.2.1)) - input.y
    let dif_z := (z + (dt * delta'3.2.2)) - input.z
    x := x - dif_x
    y := y - dif_y
    z := z - dif_z
    left := left - (1 : Int)
    if (left = (0 : Int)) ∨ ((Num.hypot (Num.hypot dif_x dif_y) dif_z) ≤ (Gen.projections.models.deformation.TOL (α := α) : α)) then
      break
  return (x, y, z)

@[nospecialize] def Gen.projections.models.deformation.Deformation.inverse {α : Type} [Num α] (self : (Gen.projections.models.deformation.Deformation α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.projections.models.deformation.Deformation.delta_t (α := α) self coord.t
  let dt := t'1
  let t'2 ← (Gen.projections.models.deformation.reverse (α := α)) self coord dt
  let shifted := t'2
  return ({ x := shifted.1, y := shifted.2.1, z := shifted.2.2, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.models.deformation.Deformation.toStep {α : Type} [Num α] (self : (Gen.projections.models.deformation.Deformation α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.models.deformation.Deformation.forward (α := α) self, inverse := Gen.projections.models.deformation.Deformation.inverse (α := α) self, input_kind := Gen.projections.models.deformation.Deformation.input_kind (α := α) self, output_kind := Gen.projections.models.deformation.Deformation.output_kind (α := α) self, distance_ellipsoid := Gen.projections.models.deformation.Deformation.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

end ProjModel
