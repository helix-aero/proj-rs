-- Written by formal/extract from src/projections/webmerc_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.merc.s00
import ProjModel.Gen.projections.webmerc_batch.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.webmerc_batch.WebMercStep (α : Type) where
  scalar : (Gen.engine.Step α)
  frame : (Gen.engine.Frame α)
  merc : (Gen.merc.Mercator α)
deriving Inhabited

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.angular_input_forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.angular_input_forward

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.angular_output_forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.angular_output_forward

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.computes_height {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.computes_height

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.degree_input_forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.degree_input_forward

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.degree_output_forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.degree_output_forward

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : (α × α) :=
  self.scalar.distance_ellipsoid

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  self.scalar.forward coord

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.forward_in_pipeline {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let t'3 := self.scalar.forward_in_pipeline coord stack
  match t'3 with
  | .ok (t'1, t'2) =>
    stack := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, stack)

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.input_kind {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Gen.engine.IoKind :=
  self.scalar.input_kind

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.inverse {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  self.scalar.inverse coord

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.inverse_in_pipeline {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let t'3 := self.scalar.inverse_in_pipeline coord stack
  match t'3 with
  | .ok (t'1, t'2) =>
    stack := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, stack)

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.needs_pipeline_stack {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.needs_pipeline_stack

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.output_kind {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Gen.engine.IoKind :=
  self.scalar.output_kind

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.output_to_metre {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : α :=
  self.scalar.output_to_metre

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.unit_projection {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : (Option (Gen.engine.UnitProjection α)) :=
  self.scalar.unit_projection

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.toStep {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.webmerc_batch.WebMercStep.forward (α := α) self, inverse := Gen.projections.webmerc_batch.WebMercStep.inverse (α := α) self, angular_input_forward := Gen.projections.webmerc_batch.WebMercStep.angular_input_forward (α := α) self, angular_output_forward := Gen.projections.webmerc_batch.WebMercStep.angular_output_forward (α := α) self, degree_input_forward := Gen.projections.webmerc_batch.WebMercStep.degree_input_forward (α := α) self, degree_output_forward := Gen.projections.webmerc_batch.WebMercStep.degree_output_forward (α := α) self, input_kind := Gen.projections.webmerc_batch.WebMercStep.input_kind (α := α) self, output_kind := Gen.projections.webmerc_batch.WebMercStep.output_kind (α := α) self, distance_ellipsoid := Gen.projections.webmerc_batch.WebMercStep.distance_ellipsoid (α := α) self, output_to_metre := Gen.projections.webmerc_batch.WebMercStep.output_to_metre (α := α) self, unit_projection := Gen.projections.webmerc_batch.WebMercStep.unit_projection (α := α) self, computes_height := Gen.projections.webmerc_batch.WebMercStep.computes_height (α := α) self, needs_pipeline_stack := Gen.projections.webmerc_batch.WebMercStep.needs_pipeline_stack (α := α) self, forward_in_pipeline := Gen.projections.webmerc_batch.WebMercStep.forward_in_pipeline (α := α) self, inverse_in_pipeline := Gen.projections.webmerc_batch.WebMercStep.inverse_in_pipeline (α := α) self }
  { base with pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.webmerc_batch.wrap {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (scalar : (Gen.engine.Step α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if frame.over = true then
    return scalar
  let t'1 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.merc.Mercator.try_sphere (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) (0.0 : α) (1.0 : α) (0.0 : α) (0.0 : α))
  let merc := t'1
  return Gen.projections.webmerc_batch.WebMercStep.toStep (α := α) ({ scalar := scalar, frame := frame, merc := merc } : (Gen.projections.webmerc_batch.WebMercStep α))

@[noinline, nospecialize] def Gen.projections.webmerc_batch.WebMercStep.forward_batch.hit {α : Type} [Num α] (a0 : (Gen.projections.webmerc_batch.WebMercStep α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) :=
  dbgTrace "opaque projections::webmerc_batch::WebMercStep::forward_batch" fun _ => default
@[implemented_by Gen.projections.webmerc_batch.WebMercStep.forward_batch.hit] opaque Gen.projections.webmerc_batch.WebMercStep.forward_batch {α : Type} [Num α] (a0 : (Gen.projections.webmerc_batch.WebMercStep α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError)))

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.forward_chunk {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let count := Int.ofNat coords.size
  let frame := self.frame
  let (lam, phi) := (Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α))
  let mut lam := lam
  let mut phi := phi
  let (east, north) := (Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α))
  let mut east := east
  let mut north := north
  let mut use_scalar := Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) false
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let slot := t'2
    let coord := Rs.idx coords t'2
    let t'5 := t'2
    if (Rs.idx failed t'5).isSome = true then
      continue
    if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
      use_scalar := Rs.setIdx use_scalar slot true
      continue
    match (Gen.engine.prepare_forward (α := α)) frame coord.x coord.y with
    | .ok (l, p) =>
      let (t'6, t'7) := (l, p)
      lam := Rs.setIdx lam slot t'6
      phi := Rs.setIdx phi slot t'7
    | .error error =>
      failed := Rs.setIdx failed t'5 (some error)
  let (t'9, t'10) := Gen.merc.Mercator.forward_rad_batch (α := α) self.merc (Rs.slice lam (0 : Int) count) (Rs.slice phi (0 : Int) count) (Rs.slice east (0 : Int) count) (Rs.slice north (0 : Int) count)
  east := Rs.blit east 0 t'9
  north := Rs.blit north 0 t'10
  for t'12 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let slot := t'12
    let t'15 := t'12
    let t'18 := t'12
    if (Rs.idx failed t'18).isSome = true then
      continue
    if (((Rs.idx use_scalar slot) = true) ∨ (¬ ((Num.isFinite (Rs.idx east slot)) = true))) ∨ (¬ ((Num.isFinite (Rs.idx north slot)) = true)) then
      match self.scalar.forward (Rs.idx coords t'15) with
      | .ok out =>
        coords := Rs.setIdx coords t'15 out
      | .error error =>
        failed := Rs.setIdx failed t'18 (some error)
      continue
    coords := Rs.setIdx coords t'15 ({ x := frame.fr_meter * ((Rs.idx east slot) + frame.x0), y := frame.fr_meter * ((Rs.idx north slot) + frame.y0), z := frame.vfr_meter * ((Rs.idx coords t'15).z + frame.z0), t := (Rs.idx coords t'15).t } : (Gen.engine.Coord α))
  return (coords, failed)

@[noinline, nospecialize] def Gen.projections.webmerc_batch.WebMercStep.inverse_batch.hit {α : Type} [Num α] (a0 : (Gen.projections.webmerc_batch.WebMercStep α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) :=
  dbgTrace "opaque projections::webmerc_batch::WebMercStep::inverse_batch" fun _ => default
@[implemented_by Gen.projections.webmerc_batch.WebMercStep.inverse_batch.hit] opaque Gen.projections.webmerc_batch.WebMercStep.inverse_batch {α : Type} [Num α] (a0 : (Gen.projections.webmerc_batch.WebMercStep α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError)))

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.inverse_chunk {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let count := Int.ofNat coords.size
  let frame := self.frame
  let ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth
  let (x, y) := (Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α))
  let mut x := x
  let mut y := y
  let (lam, phi) := (Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α))
  let mut lam := lam
  let mut phi := phi
  for (slot, coord) in coords.mapIdx fun k x => ((k : Int), x) do
    x := Rs.setIdx x slot (((frame.to_meter * coord.x) - frame.x0) * ra)
    y := Rs.setIdx y slot (((frame.to_meter * coord.y) - frame.y0) * ra)
  let (t'2, t'3) := Gen.merc.Mercator.inverse_unit_batch (α := α) self.merc (Rs.slice x (0 : Int) count) (Rs.slice y (0 : Int) count) (Rs.slice lam (0 : Int) count) (Rs.slice phi (0 : Int) count)
  lam := Rs.blit lam 0 t'2
  phi := Rs.blit phi 0 t'3
  for t'5 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let slot := t'5
    let t'8 := t'5
    let t'11 := t'5
    if (Rs.idx failed t'11).isSome = true then
      continue
    if (¬ ((Num.isFinite (Rs.idx lam slot)) = true)) ∨ (¬ ((Num.isFinite (Rs.idx phi slot)) = true)) then
      match self.scalar.inverse (Rs.idx coords t'8) with
      | .ok out =>
        coords := Rs.setIdx coords t'8 out
      | .error error =>
        failed := Rs.setIdx failed t'11 (some error)
      continue
    let mut latitude := Rs.idx phi slot
    if frame.geoc = true then
      latitude := (Gen.engine.geographic_to_geocentric (α := α)) latitude (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)
    coords := Rs.setIdx coords t'8 ({ x := (Gen.angle.adjlon (α := α)) (((Rs.idx lam slot) + frame.from_greenwich) + frame.lam0), y := latitude, z := (frame.vto_meter * (Rs.idx coords t'8).z) - frame.z0, t := (Rs.idx coords t'8).t } : (Gen.engine.Coord α))
  return (coords, failed)

end ProjModel
