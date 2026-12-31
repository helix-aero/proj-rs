-- Written by formal/extract from src/projections/datum_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.datum_ops.helmert_batch.s01
import ProjModel.Gen.engine.datum_ops.s00
import ProjModel.Gen.engine.datum_ops.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.datum_ops.WebMerc.toKernel {α : Type} [Num α] (self : Gen.engine.datum_ops.WebMerc) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.engine.datum_ops.WebMerc.forward (α := α) self, inverse := Gen.engine.datum_ops.WebMerc.inverse (α := α) self, gpu_kernel := Gen.engine.datum_ops.WebMerc.gpu_kernel (α := α) self }
  base

@[nospecialize] def Gen.engine.datum_ops.EpochShift.toStep {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.datum_ops.EpochShift.forward (α := α) self, inverse := Gen.engine.datum_ops.EpochShift.inverse (α := α) self, input_kind := Gen.engine.datum_ops.EpochShift.input_kind (α := α) self, output_kind := Gen.engine.datum_ops.EpochShift.output_kind (α := α) self, distance_ellipsoid := Gen.engine.datum_ops.EpochShift.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.datum_ops.Molodensky.toStep {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.datum_ops.Molodensky.forward (α := α) self, inverse := Gen.engine.datum_ops.Molodensky.inverse (α := α) self, input_kind := Gen.engine.datum_ops.Molodensky.input_kind (α := α) self, output_kind := Gen.engine.datum_ops.Molodensky.output_kind (α := α) self, distance_ellipsoid := Gen.engine.datum_ops.Molodensky.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.datum_ops.molodensky {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let mut t'1 : Gen.engine.datum_ops.MolodenskyForm := default
  let t'2 ← (Gen.engine.datum_ops.switch (α := α)) params "abridged"
  match t'2 with
  | some Gen.engine.datum_ops.Switch.On =>
    t'1 := Gen.engine.datum_ops.MolodenskyForm.Abridged
  | _ =>
    t'1 := Gen.engine.datum_ops.MolodenskyForm.Standard
  let form := t'1
  let t'3 ← (Gen.engine.datum_ops.required_number (α := α)) params "dx"
  let t'4 ← (Gen.engine.datum_ops.required_number (α := α)) params "dy"
  let t'5 ← (Gen.engine.datum_ops.required_number (α := α)) params "dz"
  let t'6 ← (Gen.engine.datum_ops.required_number (α := α)) params "da"
  let t'7 ← (Gen.engine.datum_ops.required_number (α := α)) params "df"
  return Gen.engine.datum_ops.Molodensky.toStep (α := α) ({ frame := frame, dx := t'3, dy := t'4, dz := t'5, da := t'6, df := t'7, form := form } : (Gen.engine.datum_ops.Molodensky α))

@[nospecialize] def Gen.engine.datum_ops.EpochShift.forward_batch {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match self.fixed with
  | some fixed =>
    let frame := self.frame
    let t'3 := Gen.engine.datum_ops.helmert_batch.run (α := α) fixed true frame.to_meter frame.fr_meter coords failed
    coords := t'3
  | none =>
    for t'6 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
      let t'9 := t'6
      let t'12 := t'6
      if (Rs.idx failed t'12).isNone = true then
        coords := Rs.setIdx coords t'9 (Gen.engine.datum_ops.EpochShift.apply (α := α) self (Rs.idx coords t'9) Gen.engine.datum_ops.Sense.Forward)
  return (coords, failed)

@[nospecialize] def Gen.engine.datum_ops.EpochShift.inverse_batch {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match self.fixed with
  | some fixed =>
    let frame := self.frame
    let t'3 := Gen.engine.datum_ops.helmert_batch.run (α := α) fixed false frame.to_meter frame.fr_meter coords failed
    coords := t'3
  | none =>
    for t'6 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
      let t'9 := t'6
      let t'12 := t'6
      if (Rs.idx failed t'12).isNone = true then
        coords := Rs.setIdx coords t'9 (Gen.engine.datum_ops.EpochShift.apply (α := α) self (Rs.idx coords t'9) Gen.engine.datum_ops.Sense.Inverse)
  return (coords, failed)

end ProjModel
