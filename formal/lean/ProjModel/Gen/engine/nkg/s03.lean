-- Written by formal/extract from src/projections/nkg.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.nkg.s00
import ProjModel.Gen.engine.nkg.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.engine.nkg.Baked (α : Type) where
  | Helmert (f0 : Gen.engine.nkg.Sense) (f1 : (Gen.engine.nkg.Shift α))
  | Other (f0 : Gen.engine.nkg.Sense) (f1 : (Gen.engine.Operation α))
deriving Inhabited

structure Gen.engine.nkg.Chain (α : Type) where
  links : (Array (Gen.engine.nkg.Baked α))
  a : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.engine.nkg.Chain.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.engine.nkg.Baked.forward {α : Type} [Num α] (self : (Gen.engine.nkg.Baked α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  match self with | Gen.engine.nkg.Baked.Helmert Gen.engine.nkg.Sense.Forward shift => (Gen.engine.nkg.apply_shift (α := α)) shift coord Gen.engine.nkg.Direction.Forward | Gen.engine.nkg.Baked.Helmert Gen.engine.nkg.Sense.Reverse shift => (Gen.engine.nkg.apply_shift (α := α)) shift coord Gen.engine.nkg.Direction.Inverse | Gen.engine.nkg.Baked.Other Gen.engine.nkg.Sense.Forward operation => Gen.engine.Operation.forward (α := α) operation coord | Gen.engine.nkg.Baked.Other Gen.engine.nkg.Sense.Reverse operation => Gen.engine.Operation.inverse (α := α) operation coord

@[nospecialize] def Gen.engine.nkg.Chain.forward {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  for link in self.links do
    let t'1 ← Gen.engine.nkg.Baked.forward (α := α) link coord
    coord := t'1
  return coord

@[nospecialize] def Gen.engine.nkg.Chain.input_kind {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.engine.nkg.Baked.inverse {α : Type} [Num α] (self : (Gen.engine.nkg.Baked α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  match self with | Gen.engine.nkg.Baked.Helmert Gen.engine.nkg.Sense.Forward shift => (Gen.engine.nkg.apply_shift (α := α)) shift coord Gen.engine.nkg.Direction.Inverse | Gen.engine.nkg.Baked.Helmert Gen.engine.nkg.Sense.Reverse shift => (Gen.engine.nkg.apply_shift (α := α)) shift coord Gen.engine.nkg.Direction.Forward | Gen.engine.nkg.Baked.Other Gen.engine.nkg.Sense.Forward operation => Gen.engine.Operation.inverse (α := α) operation coord | Gen.engine.nkg.Baked.Other Gen.engine.nkg.Sense.Reverse operation => Gen.engine.Operation.forward (α := α) operation coord

@[nospecialize] def Gen.engine.nkg.Chain.inverse {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  for link in self.links.reverse do
    let t'1 ← Gen.engine.nkg.Baked.inverse (α := α) link coord
    coord := t'1
  return coord

@[nospecialize] def Gen.engine.nkg.Chain.output_kind {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.engine.nkg.Chain.toStep {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.nkg.Chain.forward (α := α) self, inverse := Gen.engine.nkg.Chain.inverse (α := α) self, input_kind := Gen.engine.nkg.Chain.input_kind (α := α) self, output_kind := Gen.engine.nkg.Chain.output_kind (α := α) self, distance_ellipsoid := Gen.engine.nkg.Chain.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

end ProjModel
