-- Written by formal/extract from src/projections/legacy.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.legacy.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.legacy.DatumCart (α : Type) where
  wgs84 : (Gen.engine.Step α)
  local' : (Gen.engine.Step α)
  helmert : (Option (Gen.engine.Step α))
deriving Inhabited

structure Gen.engine.legacy.Legacy (α : Type) where
  inner : (Gen.engine.Step α)
  horizontal : (Option (Gen.engine.Step α))
  datum : (Option (Gen.engine.legacy.DatumCart α))
  vertical : (Option (Gen.engine.Step α))
  axis : (Option (Gen.engine.Step α))
  in_kind : Gen.engine.IoKind
  out_kind : Gen.engine.IoKind
  a : α
  es : α
deriving Inhabited

def Gen.engine.legacy.Legacy.computes_height {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Bool :=
  self.inner.computes_height || self.vertical.isSome

def Gen.engine.legacy.Legacy.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (α × α) :=
  (self.a, self.es)

def Gen.engine.legacy.Legacy.datum_forward {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.horizontal with
  | some horizontal =>
    return (← horizontal.inverse coord)
  | _ =>
    pure ()
  match self.datum with
  | some datum =>
    let t'4 ← datum.wgs84.forward coord
    coord := t'4
    match datum.helmert with
    | some helmert =>
      let t'6 ← helmert.inverse coord
      coord := t'6
    | _ =>
      pure ()
    let t'8 ← datum.local'.inverse coord
    coord := t'8
  | _ =>
    pure ()
  return coord

def Gen.engine.legacy.Legacy.before_inner {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  let t'1 ← Gen.engine.legacy.Legacy.datum_forward (α := α) self coord
  coord := t'1
  match self.vertical with
  | some vertical =>
    let t'3 ← vertical.forward coord
    coord := t'3
  | _ =>
    pure ()
  return coord

def Gen.engine.legacy.Legacy.forward {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.engine.legacy.Legacy.before_inner (α := α) self coord
  let t'2 ← self.inner.forward t'1
  let coord'3 := t'2
  match self.axis with
  | some axis =>
    axis.forward coord'3
  | _ =>
    return coord'3

def Gen.engine.legacy.Legacy.forward_in_pipeline {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let t'1 ← Gen.engine.legacy.Legacy.before_inner (α := α) self coord
  let (t'2, t'3) ← self.inner.forward_in_pipeline t'1 stack
  stack := t'3
  let coord'4 := t'2
  match self.axis with
  | some axis =>
    let t'6 ← axis.forward coord'4
    return (t'6, stack)
  | _ =>
    return (coord'4, stack)

def Gen.engine.legacy.Legacy.input_kind {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Gen.engine.IoKind :=
  self.in_kind

def Gen.engine.legacy.Legacy.datum_inverse {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.horizontal with
  | some horizontal =>
    return (← horizontal.forward coord)
  | _ =>
    pure ()
  match self.datum with
  | some datum =>
    let t'4 ← datum.local'.forward coord
    coord := t'4
    match datum.helmert with
    | some helmert =>
      let t'6 ← helmert.forward coord
      coord := t'6
    | _ =>
      pure ()
    let t'8 ← datum.wgs84.inverse coord
    coord := t'8
  | _ =>
    pure ()
  return coord

def Gen.engine.legacy.Legacy.after_inner {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.vertical with
  | some vertical =>
    let t'2 ← vertical.inverse coord
    coord := t'2
  | _ =>
    pure ()
  Gen.engine.legacy.Legacy.datum_inverse (α := α) self coord

def Gen.engine.legacy.Legacy.inverse {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut t'1 : (Gen.engine.Coord α) := default
  match self.axis with
  | some axis =>
    let t'3 ← axis.inverse coord
    t'1 := t'3
  | _ =>
    t'1 := coord
  let coord'5 := t'1
  let t'6 ← self.inner.inverse coord'5
  Gen.engine.legacy.Legacy.after_inner (α := α) self t'6

def Gen.engine.legacy.Legacy.inverse_in_pipeline {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let mut t'1 : (Gen.engine.Coord α) := default
  match self.axis with
  | some axis =>
    let t'3 ← axis.inverse coord
    t'1 := t'3
  | _ =>
    t'1 := coord
  let coord'5 := t'1
  let (t'6, t'7) ← self.inner.inverse_in_pipeline coord'5 stack
  stack := t'7
  let t'8 ← Gen.engine.legacy.Legacy.after_inner (α := α) self t'6
  return (t'8, stack)

def Gen.engine.legacy.Legacy.needs_pipeline_stack {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Bool :=
  self.inner.needs_pipeline_stack

def Gen.engine.legacy.Legacy.output_kind {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Gen.engine.IoKind :=
  self.out_kind

def Gen.engine.legacy.Legacy.toStep {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.legacy.Legacy.forward (α := α) self, inverse := Gen.engine.legacy.Legacy.inverse (α := α) self, input_kind := Gen.engine.legacy.Legacy.input_kind (α := α) self, output_kind := Gen.engine.legacy.Legacy.output_kind (α := α) self, distance_ellipsoid := Gen.engine.legacy.Legacy.distance_ellipsoid (α := α) self, computes_height := Gen.engine.legacy.Legacy.computes_height (α := α) self, needs_pipeline_stack := Gen.engine.legacy.Legacy.needs_pipeline_stack (α := α) self, forward_in_pipeline := Gen.engine.legacy.Legacy.forward_in_pipeline (α := α) self, inverse_in_pipeline := Gen.engine.legacy.Legacy.inverse_in_pipeline (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

def Gen.engine.legacy.Legacy.after_inner_batch {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match self.vertical with
  | some vertical =>
    let (t'3, t'4) := vertical.inverse_batch coords failed
    coords := t'3
    failed := t'4
  | _ =>
    pure ()
  match self.horizontal with
  | some horizontal =>
    let (t'8, t'9) := horizontal.forward_batch coords failed
    coords := t'8
    failed := t'9
  | _ =>
    match self.datum with
    | some datum =>
      let (t'13, t'14) := datum.local'.forward_batch coords failed
      coords := t'13
      failed := t'14
      match datum.helmert with
      | some helmert =>
        let (t'17, t'18) := helmert.forward_batch coords failed
        coords := t'17
        failed := t'18
      | _ =>
        pure ()
      let (t'21, t'22) := datum.wgs84.inverse_batch coords failed
      coords := t'21
      failed := t'22
    | _ =>
      pure ()
  return (coords, failed)

def Gen.engine.legacy.Legacy.before_inner_batch {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match self.horizontal with
  | some horizontal =>
    let (t'3, t'4) := horizontal.inverse_batch coords failed
    coords := t'3
    failed := t'4
  | _ =>
    match self.datum with
    | some datum =>
      let (t'8, t'9) := datum.wgs84.forward_batch coords failed
      coords := t'8
      failed := t'9
      match datum.helmert with
      | some helmert =>
        let (t'12, t'13) := helmert.inverse_batch coords failed
        coords := t'12
        failed := t'13
      | _ =>
        pure ()
      let (t'16, t'17) := datum.local'.inverse_batch coords failed
      coords := t'16
      failed := t'17
    | _ =>
      pure ()
  match self.vertical with
  | some vertical =>
    let (t'21, t'22) := vertical.forward_batch coords failed
    coords := t'21
    failed := t'22
  | _ =>
    pure ()
  return (coords, failed)

def Gen.engine.legacy.Legacy.forward_batch {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  if self.inner.needs_pipeline_stack = true then
    let (t'2, t'3) := Gen.engine.legacy.one_by_one (α := α) coords failed (fun (coord : (Gen.engine.Coord α)) => Gen.engine.legacy.Legacy.forward (α := α) self coord)
    coords := t'2
    failed := t'3
    return (coords, failed)
  let (t'5, t'6) := Gen.engine.legacy.Legacy.before_inner_batch (α := α) self coords failed
  coords := t'5
  failed := t'6
  let (t'8, t'9) := self.inner.forward_batch coords failed
  coords := t'8
  failed := t'9
  match self.axis with
  | some axis =>
    let (t'12, t'13) := axis.forward_batch coords failed
    coords := t'12
    failed := t'13
  | _ =>
    pure ()
  return (coords, failed)

def Gen.engine.legacy.Legacy.inverse_batch {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  if self.inner.needs_pipeline_stack = true then
    let (t'2, t'3) := Gen.engine.legacy.one_by_one (α := α) coords failed (fun (coord : (Gen.engine.Coord α)) => Gen.engine.legacy.Legacy.inverse (α := α) self coord)
    coords := t'2
    failed := t'3
    return (coords, failed)
  match self.axis with
  | some axis =>
    let (t'6, t'7) := axis.inverse_batch coords failed
    coords := t'6
    failed := t'7
  | _ =>
    pure ()
  let (t'10, t'11) := self.inner.inverse_batch coords failed
  coords := t'10
  failed := t'11
  let (t'13, t'14) := Gen.engine.legacy.Legacy.after_inner_batch (α := α) self coords failed
  coords := t'13
  failed := t'14
  return (coords, failed)

end ProjModel
