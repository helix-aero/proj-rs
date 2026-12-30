-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.classic_batch.s01
import ProjModel.Gen.engine.classic_batch.s02
import ProjModel.Gen.engine.failure_log.s02
import ProjModel.Gen.engine.plan.s02
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s02
import ProjModel.Gen.lcc.s02
import ProjModel.Gen.log_channel
import ProjModel.Gen.merc.s02
import ProjModel.Gen.proj.s00
import ProjModel.Gen.tmerc.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.Pipeline (α : Type) where
  reads : Gen.engine.IoKind
  writes : Gen.engine.IoKind
  steps : (Array (Gen.engine.PipeStep α))
  forward_plan : (Array (Gen.engine.plan.Exec α))
  inverse_plan : (Array (Gen.engine.plan.Exec α))
  stack : (Gen.engine.PipelineStack α)
  uses_stack : Bool
  batch_stack_forward : Bool
  batch_stack_inverse : Bool
  a : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.engine.Pipeline.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.engine.Pipeline.lock_stack {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) : (Gen.engine.PipelineStack α) :=
  (.ok self.stack : Except Unit _).toOption.getD default

@[nospecialize] def Gen.engine.Pipeline.forward {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ (self.uses_stack = true) then
    return (← (Gen.engine.plan.run (α := α)) self.forward_plan coord)
  let t'3 := Gen.engine.plan.run_in_pipeline (α := α) self.forward_plan coord (Gen.engine.Pipeline.lock_stack (α := α) self)
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  Except.map (fun x => x.1) t'3

@[nospecialize] def Gen.engine.Pipeline.input_kind {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) : Gen.engine.IoKind :=
  self.reads

@[nospecialize] def Gen.engine.Pipeline.inverse {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ (self.uses_stack = true) then
    return (← (Gen.engine.plan.run (α := α)) self.inverse_plan coord)
  let t'3 := Gen.engine.plan.run_in_pipeline (α := α) self.inverse_plan coord (Gen.engine.Pipeline.lock_stack (α := α) self)
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  Except.map (fun x => x.1) t'3

@[nospecialize] def Gen.engine.Pipeline.output_kind {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) : Gen.engine.IoKind :=
  self.writes

@[nospecialize] def Gen.engine.Pipeline.pipeline_failure {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) (coord : (Gen.engine.Coord α)) (inverse_chain : Bool) : (Option (Option String)) :=
  some ((Gen.engine.failure_log.pipeline_failure (α := α)) self.steps coord inverse_chain)

@[nospecialize] def Gen.engine.Pipeline.toStep {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.Pipeline.forward (α := α) self, inverse := Gen.engine.Pipeline.inverse (α := α) self, pipeline_failure := Gen.engine.Pipeline.pipeline_failure (α := α) self, input_kind := Gen.engine.Pipeline.input_kind (α := α) self, output_kind := Gen.engine.Pipeline.output_kind (α := α) self, distance_ellipsoid := Gen.engine.Pipeline.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.Operation.failure_message {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) : (Option String) :=
  (let inverse_chain := decide (way = Gen.proj.Direction.Inverse); let failure := ((Gen.log_channel.muted (α := α)) (fun (_ : Unit) => self.step.pipeline_failure coord inverse_chain) : (Option (Option String))); (let t'1 := failure; match t'1 with | some line => line | none => (if (inverse_chain = true) then none else (match t'1 with | none => (Gen.engine.failure_log.operation_failure (α := α)) self.name self.step coord | _ => default)) | _ => (match t'1 with | none => (Gen.engine.failure_log.operation_failure (α := α)) self.name self.step coord | _ => default)))

@[nospecialize] def Gen.engine.Classic.vectorized {α : Type} [Num α] (self : (Gen.engine.Classic α)) : (Option (Gen.engine.classic_batch.Vectorized α)) := do
  let t'1 ← self.batch
  some ({ frame := self.frame, scalar := Gen.engine.Classic.toStep (α := α) self, batch := t'1 } : (Gen.engine.classic_batch.Vectorized α))

@[nospecialize] def Gen.engine.Classic.forward_batch {α : Type} [Num α] (self : (Gen.engine.Classic α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match Gen.engine.Classic.vectorized (α := α) self with
  | some step =>
    let (t'3, t'4) := Gen.engine.classic_batch.forward (α := α) step coords failed
    coords := t'3
    failed := t'4
  | none =>
    let (t'7, t'8) := Gen.engine.classic_batch.one_by_one (α := α) coords failed (fun (coord : (Gen.engine.Coord α)) => Gen.engine.Classic.forward (α := α) self coord)
    coords := t'7
    failed := t'8
  return (coords, failed)

@[nospecialize] def Gen.engine.Classic.inverse_batch {α : Type} [Num α] (self : (Gen.engine.Classic α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match Gen.engine.Classic.vectorized (α := α) self with
  | some step =>
    let (t'3, t'4) := Gen.engine.classic_batch.inverse (α := α) step coords failed
    coords := t'3
    failed := t'4
  | none =>
    let (t'7, t'8) := Gen.engine.classic_batch.one_by_one (α := α) coords failed (fun (coord : (Gen.engine.Coord α)) => Gen.engine.Classic.inverse (α := α) self coord)
    coords := t'7
    failed := t'8
  return (coords, failed)

@[nospecialize] def Gen.engine.LccBatch.forward {α : Type} [Num α] (self : (Gen.engine.LccBatch α)) (lon_rad : (Array α)) (lat_rad : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let (lon_deg, lat_deg) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let t'2 := Gen.engine.to_degrees_chunk (α := α) lon_rad lon_deg
  lon_deg := t'2
  let t'4 := Gen.engine.to_degrees_chunk (α := α) lat_rad lat_deg
  lat_deg := t'4
  let count := Int.ofNat lon_rad.size
  let (t'6, t'7) := Gen.lcc.Lcc.forward_batch (α := α) self.f0 (Rs.slice lon_deg (0 : Int) count) (Rs.slice lat_deg (0 : Int) count) east north
  east := t'6
  north := t'7
  return (east, north)

@[nospecialize] def Gen.engine.LccBatch.inverse {α : Type} [Num α] (self : (Gen.engine.LccBatch α)) (east : (Array α)) (north : (Array α)) (lon_deg : (Array α)) (lat_deg : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let (t'2, t'3) := Gen.lcc.Lcc.inverse_batch (α := α) self.f0 east north lon_deg lat_deg
  lon_deg := t'2
  lat_deg := t'3
  return (lon_deg, lat_deg)

@[nospecialize] def Gen.engine.LccBatch.toProjectedBatch {α : Type} [Num α] (self : (Gen.engine.LccBatch α)) : (Gen.engine.ProjectedBatch α) :=
  let base : (Gen.engine.ProjectedBatch α) := { (default : (Gen.engine.ProjectedBatch α)) with forward := Gen.engine.LccBatch.forward (α := α) self, inverse := Gen.engine.LccBatch.inverse (α := α) self }
  base

@[nospecialize] def Gen.engine.MercBatch.forward {α : Type} [Num α] (self : (Gen.engine.MercBatch α)) (lon_rad : (Array α)) (lat_rad : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let (lon_deg, lat_deg) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let t'2 := Gen.engine.to_degrees_chunk (α := α) lon_rad lon_deg
  lon_deg := t'2
  let t'4 := Gen.engine.to_degrees_chunk (α := α) lat_rad lat_deg
  lat_deg := t'4
  let count := Int.ofNat lon_rad.size
  let (t'6, t'7) := Gen.merc.Mercator.forward_batch (α := α) self.f0 (Rs.slice lon_deg (0 : Int) count) (Rs.slice lat_deg (0 : Int) count) east north
  east := t'6
  north := t'7
  return (east, north)

@[nospecialize] def Gen.engine.MercBatch.inverse {α : Type} [Num α] (self : (Gen.engine.MercBatch α)) (east : (Array α)) (north : (Array α)) (lon_deg : (Array α)) (lat_deg : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let (t'2, t'3) := Gen.merc.Mercator.inverse_batch (α := α) self.f0 east north lon_deg lat_deg
  lon_deg := t'2
  lat_deg := t'3
  return (lon_deg, lat_deg)

@[nospecialize] def Gen.engine.MercBatch.toProjectedBatch {α : Type} [Num α] (self : (Gen.engine.MercBatch α)) : (Gen.engine.ProjectedBatch α) :=
  let base : (Gen.engine.ProjectedBatch α) := { (default : (Gen.engine.ProjectedBatch α)) with forward := Gen.engine.MercBatch.forward (α := α) self, inverse := Gen.engine.MercBatch.inverse (α := α) self }
  base

@[nospecialize] def Gen.engine.Pipeline.forward_batch {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  if (self.uses_stack = true) ∧ (¬ (self.batch_stack_forward = true)) then
    for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
      let t'5 := t'2
      let t'8 := t'2
      if (Rs.idx failed t'8).isNone = true then
        match Gen.engine.Pipeline.forward (α := α) self (Rs.idx coords t'5) with
        | .ok out =>
          coords := Rs.setIdx coords t'5 out
        | .error error =>
          failed := Rs.setIdx failed t'8 (some error)
    return (coords, failed)
  let (t'10, t'11) := Gen.engine.plan.run_batch (α := α) self.forward_plan coords failed
  coords := t'10
  failed := t'11
  return (coords, failed)

@[nospecialize] def Gen.engine.Pipeline.inverse_batch {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  if (self.uses_stack = true) ∧ (¬ (self.batch_stack_inverse = true)) then
    for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
      let t'5 := t'2
      let t'8 := t'2
      if (Rs.idx failed t'8).isNone = true then
        match Gen.engine.Pipeline.inverse (α := α) self (Rs.idx coords t'5) with
        | .ok out =>
          coords := Rs.setIdx coords t'5 out
        | .error error =>
          failed := Rs.setIdx failed t'8 (some error)
    return (coords, failed)
  let (t'10, t'11) := Gen.engine.plan.run_batch (α := α) self.inverse_plan coords failed
  coords := t'10
  failed := t'11
  return (coords, failed)

@[nospecialize] def Gen.engine.TmercBatch.forward {α : Type} [Num α] (self : (Gen.engine.TmercBatch α)) (lon_rad : (Array α)) (lat_rad : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let (t'2, t'3) := Gen.tmerc.Tmerc.forward_rad_batch (α := α) self.f0 lon_rad lat_rad east north
  east := t'2
  north := t'3
  return (east, north)

@[nospecialize] def Gen.engine.TmercBatch.inverse {α : Type} [Num α] (self : (Gen.engine.TmercBatch α)) (east : (Array α)) (north : (Array α)) (lon_deg : (Array α)) (lat_deg : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let (t'2, t'3) := Gen.tmerc.Tmerc.inverse_batch (α := α) self.f0 east north lon_deg lat_deg
  lon_deg := t'2
  lat_deg := t'3
  return (lon_deg, lat_deg)

@[nospecialize] def Gen.engine.TmercBatch.toProjectedBatch {α : Type} [Num α] (self : (Gen.engine.TmercBatch α)) : (Gen.engine.ProjectedBatch α) :=
  let base : (Gen.engine.ProjectedBatch α) := { (default : (Gen.engine.ProjectedBatch α)) with forward := Gen.engine.TmercBatch.forward (α := α) self, inverse := Gen.engine.TmercBatch.inverse (α := α) self }
  base

end ProjModel
