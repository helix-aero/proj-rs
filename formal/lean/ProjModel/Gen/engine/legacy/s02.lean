-- Written by formal/extract from src/projections/legacy.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.datum_ops.s01
import ProjModel.Gen.engine.legacy.s00
import ProjModel.Gen.engine.legacy.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.legacy.changes_datum {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : Bool := Id.run do
  if ¬ ((Gen.engine.Params.flag (α := α) params "towgs84") = true) then
    return false
  let shift := (Gen.engine.datum_ops.towgs84_values (α := α)) ((Gen.engine.Params.text (α := α) params "towgs84").getD "")
  return !(((Gen.engine.legacy.wgs84_earth (α := α)) frame.earth) && ((Option.map (fun (shift'1 : (Array α)) => shift'1.all (fun (value : α) => decide (Num.eq value (0.0 : α)))) shift.toOption).getD false))

@[nospecialize] def Gen.engine.legacy.applies {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : Bool := Id.run do
  if (Gen.engine.Params.flag (α := α) params "break_cs2cs_recursion") = true then
    return false
  return ((((Gen.engine.legacy.changes_datum (α := α)) params frame) || (Gen.engine.Params.flag (α := α) params "nadgrids")) || (Gen.engine.Params.flag (α := α) params "geoidgrids")) || ((Gen.engine.legacy.swapped (α := α)) params)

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
  prepare : Gen.engine.Prepare
  entry : (Gen.engine.Frame α)
  in_kind : Gen.engine.IoKind
  out_kind : Gen.engine.IoKind
  a : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.engine.legacy.Legacy.computes_height {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Bool :=
  self.inner.computes_height || self.vertical.isSome

@[nospecialize] def Gen.engine.legacy.Legacy.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.engine.legacy.Legacy.cartesian_helmert {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (Option (Gen.engine.Step α)) :=
  (self.datum.bind (fun (datum : (Gen.engine.legacy.DatumCart α)) => datum.helmert)).filter (fun (_ : (Gen.engine.Step α)) => (decide (self.prepare = Gen.engine.Prepare.Run)) && (decide (self.in_kind = Gen.engine.IoKind.Cartesian)))

@[nospecialize] def Gen.engine.legacy.Legacy.datum_forward {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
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

@[nospecialize] def Gen.engine.legacy.Legacy.before_inner {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match Gen.engine.legacy.Legacy.cartesian_helmert (α := α) self with
  | some helmert =>
    return (← helmert.inverse coord)
  | _ =>
    pure ()
  if (self.prepare = Gen.engine.Prepare.Skip) ∨ (self.in_kind ≠ Gen.engine.IoKind.Angular) then
    return coord
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ coord with x := (Num.nan : α), y := (Num.nan : α) } : (Gen.engine.Coord α))
  let t'3 ← (Gen.engine.prepare_forward (α := α)) self.entry coord.x coord.y
  let (t'4, t'5) := t'3
  coord := ({ coord with x := t'4 } : (Gen.engine.Coord α))
  coord := ({ coord with y := t'5 } : (Gen.engine.Coord α))
  let t'6 ← Gen.engine.legacy.Legacy.datum_forward (α := α) self coord
  coord := t'6
  match self.vertical with
  | some vertical =>
    let t'8 ← vertical.forward coord
    coord := t'8
  | _ =>
    pure ()
  return coord

@[nospecialize] def Gen.engine.legacy.Legacy.forward {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.engine.legacy.Legacy.before_inner (α := α) self coord
  let t'2 ← self.inner.forward t'1
  let coord'3 := t'2
  match self.axis with
  | some axis =>
    axis.forward coord'3
  | _ =>
    return coord'3

@[nospecialize] def Gen.engine.legacy.Legacy.forward_in_pipeline {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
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

@[nospecialize] def Gen.engine.legacy.Legacy.input_kind {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Gen.engine.IoKind :=
  self.in_kind

@[nospecialize] def Gen.engine.legacy.Legacy.datum_inverse {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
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

@[nospecialize] def Gen.engine.legacy.Legacy.after_inner {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  if self.in_kind ≠ Gen.engine.IoKind.Angular then
    return coord
  match self.vertical with
  | some vertical =>
    let t'2 ← vertical.inverse coord
    coord := t'2
  | _ =>
    pure ()
  let t'4 ← Gen.engine.legacy.Legacy.datum_inverse (α := α) self coord
  coord := t'4
  if self.entry.geoc = true then
    coord := ({ coord with y := (Gen.engine.geographic_to_geocentric (α := α)) coord.y self.entry.factor_one_es } : (Gen.engine.Coord α))
  return coord

@[nospecialize] def Gen.engine.legacy.Legacy.axis_back {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (Option (Gen.engine.Step α)) :=
  self.axis.filter (fun (_ : (Gen.engine.Step α)) => decide (self.prepare = Gen.engine.Prepare.Run))

@[nospecialize] def Gen.engine.legacy.Legacy.inverse {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut t'1 : (Gen.engine.Coord α) := default
  match Gen.engine.legacy.Legacy.axis_back (α := α) self with
  | some axis =>
    let t'3 ← axis.inverse coord
    t'1 := t'3
  | _ =>
    t'1 := coord
  let coord'5 := t'1
  let t'6 ← self.inner.inverse coord'5
  Gen.engine.legacy.Legacy.after_inner (α := α) self t'6

@[nospecialize] def Gen.engine.legacy.Legacy.inverse_in_pipeline {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let mut t'1 : (Gen.engine.Coord α) := default
  match Gen.engine.legacy.Legacy.axis_back (α := α) self with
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

@[nospecialize] def Gen.engine.legacy.Legacy.needs_pipeline_stack {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Bool :=
  self.inner.needs_pipeline_stack

@[nospecialize] def Gen.engine.legacy.Legacy.output_kind {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Gen.engine.IoKind :=
  self.out_kind

@[nospecialize] def Gen.engine.legacy.Legacy.output_to_metre {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : α :=
  self.inner.output_to_metre

@[nospecialize] def Gen.engine.legacy.Legacy.unit_projection {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (Option (Gen.engine.UnitProjection α)) :=
  self.inner.unit_projection

@[nospecialize] def Gen.engine.legacy.Legacy.toStep {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.legacy.Legacy.forward (α := α) self, inverse := Gen.engine.legacy.Legacy.inverse (α := α) self, input_kind := Gen.engine.legacy.Legacy.input_kind (α := α) self, output_kind := Gen.engine.legacy.Legacy.output_kind (α := α) self, distance_ellipsoid := Gen.engine.legacy.Legacy.distance_ellipsoid (α := α) self, output_to_metre := Gen.engine.legacy.Legacy.output_to_metre (α := α) self, unit_projection := Gen.engine.legacy.Legacy.unit_projection (α := α) self, computes_height := Gen.engine.legacy.Legacy.computes_height (α := α) self, needs_pipeline_stack := Gen.engine.legacy.Legacy.needs_pipeline_stack (α := α) self, forward_in_pipeline := Gen.engine.legacy.Legacy.forward_in_pipeline (α := α) self, inverse_in_pipeline := Gen.engine.legacy.Legacy.inverse_in_pipeline (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.legacy.Legacy.after_inner_batch {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  if self.in_kind ≠ Gen.engine.IoKind.Angular then
    return (coords, failed)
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
  if self.entry.geoc = true then
    for t'25 in Rs.rangeI 0 (Int.ofNat coords.size) do
      let t'28 := t'25
      coords := Rs.setIdx coords t'28 ({ (Rs.idx coords t'28) with y := (Gen.engine.geographic_to_geocentric (α := α)) (Rs.idx coords t'28).y self.entry.factor_one_es } : (Gen.engine.Coord α))
  return (coords, failed)

@[nospecialize] def Gen.engine.legacy.Legacy.before_inner_batch {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match Gen.engine.legacy.Legacy.cartesian_helmert (α := α) self with
  | some helmert =>
    let (t'3, t'4) := helmert.inverse_batch coords failed
    coords := t'3
    failed := t'4
    return (coords, failed)
  | _ =>
    pure ()
  if (self.prepare = Gen.engine.Prepare.Skip) ∨ (self.in_kind ≠ Gen.engine.IoKind.Angular) then
    return (coords, failed)
  for t'7 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let t'10 := t'7
    let t'13 := t'7
    if (((Rs.idx failed t'13).isSome = true) ∨ ((Num.isNan (Rs.idx coords t'10).x) = true)) ∨ ((Num.isNan (Rs.idx coords t'10).y) = true) then
      continue
    match (Gen.engine.prepare_forward (α := α)) self.entry (Rs.idx coords t'10).x (Rs.idx coords t'10).y with
    | .ok (x, y) =>
      let (t'14, t'15) := (x, y)
      coords := Rs.setIdx coords t'10 ({ (Rs.idx coords t'10) with x := t'14 } : (Gen.engine.Coord α))
      coords := Rs.setIdx coords t'10 ({ (Rs.idx coords t'10) with y := t'15 } : (Gen.engine.Coord α))
    | .error error =>
      failed := Rs.setIdx failed t'13 (some error)
  match self.horizontal with
  | some horizontal =>
    let (t'18, t'19) := horizontal.inverse_batch coords failed
    coords := t'18
    failed := t'19
  | _ =>
    match self.datum with
    | some datum =>
      let (t'23, t'24) := datum.wgs84.forward_batch coords failed
      coords := t'23
      failed := t'24
      match datum.helmert with
      | some helmert =>
        let (t'27, t'28) := helmert.inverse_batch coords failed
        coords := t'27
        failed := t'28
      | _ =>
        pure ()
      let (t'31, t'32) := datum.local'.inverse_batch coords failed
      coords := t'31
      failed := t'32
    | _ =>
      pure ()
  match self.vertical with
  | some vertical =>
    let (t'36, t'37) := vertical.forward_batch coords failed
    coords := t'36
    failed := t'37
  | _ =>
    pure ()
  return (coords, failed)

@[nospecialize] def Gen.engine.legacy.Legacy.forward_batch {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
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

@[nospecialize] def Gen.engine.legacy.Legacy.inverse_batch {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  if self.inner.needs_pipeline_stack = true then
    let (t'2, t'3) := Gen.engine.legacy.one_by_one (α := α) coords failed (fun (coord : (Gen.engine.Coord α)) => Gen.engine.legacy.Legacy.inverse (α := α) self coord)
    coords := t'2
    failed := t'3
    return (coords, failed)
  match Gen.engine.legacy.Legacy.axis_back (α := α) self with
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
