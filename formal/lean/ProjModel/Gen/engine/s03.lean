-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.classic_batch.s01
import ProjModel.Gen.engine.classic_batch.s02
import ProjModel.Gen.engine.failure_log.s02
import ProjModel.Gen.engine.plan.s02
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s02
import ProjModel.Gen.error
import ProjModel.Gen.gpu.program
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.lcc.s02
import ProjModel.Gen.log_channel
import ProjModel.Gen.merc.s00
import ProjModel.Gen.merc.s02
import ProjModel.Gen.proj.s00
import ProjModel.Gen.projmath
import ProjModel.Gen.tmerc.s00
import ProjModel.Gen.tmerc.s02
import ProjModel.Gen.tmerc_approx.s00
import ProjModel.Gen.tmerc_approx.s02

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

@[nospecialize] def Gen.engine.Pipeline.lower_gpu {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) (way : Gen.proj.Direction) (program : (Gen.gpu.program.GpuProgram α)) : (Bool × (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program := program
  if self.uses_stack = true then
    return (false, program)
  let plan := if way = Gen.proj.Direction.Inverse then self.inverse_plan else self.forward_plan
  let (t'1, t'2) := Gen.engine.plan.lower_gpu (α := α) plan program
  program := t'2
  return (t'1, program)

@[nospecialize] def Gen.engine.Pipeline.output_kind {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) : Gen.engine.IoKind :=
  self.writes

@[nospecialize] def Gen.engine.Pipeline.pipeline_failure {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) (coord : (Gen.engine.Coord α)) (inverse_chain : Bool) : (Option (Option String)) :=
  some ((Gen.engine.failure_log.pipeline_failure (α := α)) self.steps coord inverse_chain)

@[nospecialize] def Gen.engine.Pipeline.toStep {α : Type} [Num α] (self : (Gen.engine.Pipeline α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.Pipeline.forward (α := α) self, inverse := Gen.engine.Pipeline.inverse (α := α) self, pipeline_failure := Gen.engine.Pipeline.pipeline_failure (α := α) self, input_kind := Gen.engine.Pipeline.input_kind (α := α) self, output_kind := Gen.engine.Pipeline.output_kind (α := α) self, distance_ellipsoid := Gen.engine.Pipeline.distance_ellipsoid (α := α) self, lower_gpu := Gen.engine.Pipeline.lower_gpu (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.classic_tmerc {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.engine.Step α) :=
  (let kernel := (Gen.tmerc.Tmerc.from_radians (α := α)) frame.earth (0.0 : α) frame.phi0 frame.k0 (0.0 : α) (0.0 : α); let batch := Gen.engine.TmercBatch.mk kernel; Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame (Gen.tmerc.Tmerc.toKernel (α := α) kernel)))

@[nospecialize] def Gen.engine.build_etmerc {α : Type} [Num α] (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity: it should not be zero")
  return (Gen.engine.classic_tmerc (α := α)) frame

@[nospecialize] def Gen.engine.build_lcc {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let lat1 := t'1.getD (0.0 : α)
  let t'2 ← Gen.engine.Params.radians (α := α) params "lat_2"
  let lat2 := t'2
  let mut t'3 : α := default
  let mut t'4 : Bool := lat2.isNone
  if t'4 then
    let t'5 ← Gen.engine.Params.radians (α := α) params "lat_0"
    t'4 := t'5.isNone
  if t'4 = true then
    t'3 := lat1
  else
    t'3 := frame.phi0
  let phi0 := t'3
  let lat2'6 := lat2.getD lat1
  let EPS10 : α := (1.0e-10 : α)
  if (Num.abs (lat1 + lat2'6)) < EPS10 then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0")
  if ((Num.abs (Num.cos lat1)) < EPS10) ∨ ((Num.abs lat1) ≥ (Rs.fracPi2 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1: |lat_1| should be < 90°")
  if ((Num.abs (Num.cos lat2'6)) < EPS10) ∨ ((Num.abs lat2'6) ≥ (Rs.fracPi2 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_2: |lat_2| should be < 90°")
  let t'7 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0") else ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity")) ((Gen.lcc.Lcc.from_radians (α := α)) frame.earth (0.0 : α) phi0 lat1 lat2'6 frame.k0)
  let lcc := t'7
  let batch := Gen.engine.LccBatch.mk lcc
  return Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame (Gen.lcc.Lcc.toKernel (α := α) lcc))

@[nospecialize] def Gen.engine.build_merc {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let mut k0 := frame.k0
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_ts"
  match t'1 with
  | some lat_ts =>
    if (Num.abs lat_ts) ≥ (Rs.fracPi2 : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_ts: |lat_ts| should be <= 90°")
    k0 := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then (Num.cos lat_ts) else ((Gen.projmath.msfn (α := α)) (Num.sin lat_ts) (Num.cos lat_ts) (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth))
  | _ =>
    pure ()
  let mut t'2 : (Gen.merc.Mercator α) := default
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    let t'3 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "k_0") ((Gen.merc.Mercator.try_sphere (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) (0.0 : α) k0 (0.0 : α) (0.0 : α))
    t'2 := t'3
  else
    let t'4 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "k_0") ((Gen.merc.Mercator.try_ellipsoid (α := α)) frame.earth (0.0 : α) k0 (0.0 : α) (0.0 : α))
    t'2 := t'4
  let merc := t'2
  return Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame (Gen.merc.Mercator.toKernel (α := α) merc))

@[nospecialize] def Gen.engine.classic_approx {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.engine.Step α) :=
  (let kernel := (Gen.tmerc_approx.ApproxTmerc.from_radians (α := α)) frame.earth (0.0 : α) frame.phi0 frame.k0 (0.0 : α) (0.0 : α); Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame (Gen.tmerc_approx.ApproxTmerc.toKernel (α := α) kernel)))

@[nospecialize] def Gen.engine.build_tmerc {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.tmerc_algo (α := α)) params
  let algo := t'1
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    return (Gen.engine.sphere_tmerc_step (α := α)) frame
  let t'2 := algo
  match t'2 with
  | Gen.engine.TmercAlgo.Evenden =>
    return (Gen.engine.classic_approx (α := α)) frame
  | Gen.engine.TmercAlgo.Exact =>
    return (Gen.engine.classic_tmerc (α := α)) frame
  | Gen.engine.TmercAlgo.Auto =>
    if (((Gen.engine.auto_is_exact_only (α := α)) (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) frame.phi0 frame.k0) = true) then
      return (Gen.engine.classic_tmerc (α := α)) frame
    else
      match t'2 with
      | Gen.engine.TmercAlgo.Auto =>
        let t'7 ← (Gen.engine.exact_from_frame (α := α)) frame
        let exact' := t'7
        let t'8 ← (Gen.engine.approx_from_degrees (α := α)) frame (Rs.toDegrees frame.lam0) (Rs.toDegrees frame.phi0) frame.k0 frame.x0 frame.y0
        let approx := t'8
        return (Gen.engine.native_auto (α := α)) frame exact' approx frame.lam0 frame.x0 frame.y0 (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
      | _ =>
        throw default
  | _ =>
    match t'2 with
    | Gen.engine.TmercAlgo.Auto =>
      let t'10 ← (Gen.engine.exact_from_frame (α := α)) frame
      let exact' := t'10
      let t'11 ← (Gen.engine.approx_from_degrees (α := α)) frame (Rs.toDegrees frame.lam0) (Rs.toDegrees frame.phi0) frame.k0 frame.x0 frame.y0
      let approx := t'11
      return (Gen.engine.native_auto (α := α)) frame exact' approx frame.lam0 frame.x0 frame.y0 (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
    | _ =>
      throw default

@[nospecialize] def Gen.engine.build_utm {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity: it should not be zero")
  if ¬ ((decide ((-1000.0 : α) ≤ frame.lam0) && decide (frame.lam0 ≤ (1000.0 : α))) = true) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lon_0")
  let invalid_zone := fun (_ : Unit) => (Gen.engine.CreateError.illegal (α := α)) "Invalid value for zone"
  let mut t'1 : Int := default
  match Gen.engine.Params.text (α := α) params "zone" with
  | some _ =>
    let t'2 ← Except.mapError (fun (_ : Gen.engine.CreateError) => invalid_zone ()) (Gen.engine.Params.integer (α := α) params "zone")
    let t'3 ← Rs.okOr t'2 (invalid_zone ())
    t'1 := t'3
  | none =>
    let index := Num.floor (((((Gen.angle.adjlon (α := α)) frame.lam0) + (Num.pi : α)) * (30.0 : α)) / (Num.pi : α))
    t'1 := (((Rs.rangeI (0 : Int) (60 : Int)).reverse.find? (fun (zone : Int) => decide ((Num.ofInt zone : α) ≤ index))).getD (0 : Int)) + (1 : Int)
  let zone := t'1
  let t'4 ← Except.mapError (fun (_ : Unit) => invalid_zone ()) (if 0 ≤ zone ∧ zone ≤ (2 ^ 32 - 1) then Except.ok zone else Except.error ())
  let zone'5 := t'4
  let t'6 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => invalid_zone ()) ((Gen.tmerc.UtmZone.try_new (α := α)) zone'5)
  let zone'7 := t'6
  let hemisphere := if (Gen.engine.Params.is_on (α := α) params "south") = true then Gen.tmerc.Hemisphere.South else Gen.tmerc.Hemisphere.North
  let t'8 ← (Gen.engine.tmerc_algo (α := α)) params
  let algo := t'8
  let lon0 := (((Num.ofInt (Gen.tmerc.UtmZone.number (α := α) zone'7) : α) - (0.5 : α)) * (6.0 : α)) - (180.0 : α)
  let y0 := match hemisphere with | Gen.tmerc.Hemisphere.North => (0.0 : α) | Gen.tmerc.Hemisphere.South => (10000000.0 : α)
  let lam0 := (Gen.tmerc.utm_central_meridian (α := α)) zone'7
  let k0 := (0.9996 : α)
  let exact' := fun (_ : Unit) => Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "zone") ((Gen.tmerc.Tmerc.utm (α := α)) zone'7 hemisphere frame.earth)
  let approx := fun (_ : Unit) => (Gen.engine.approx_from_degrees (α := α)) frame lon0 (0.0 : α) k0 (500000.0 : α) y0
  let mut utm_frame := frame
  utm_frame := ({ utm_frame with lam0 := lam0 } : (Gen.engine.Frame α))
  utm_frame := ({ utm_frame with phi0 := (0.0 : α) } : (Gen.engine.Frame α))
  utm_frame := ({ utm_frame with k0 := k0 } : (Gen.engine.Frame α))
  utm_frame := ({ utm_frame with x0 := (500000.0 : α) } : (Gen.engine.Frame α))
  utm_frame := ({ utm_frame with y0 := y0 } : (Gen.engine.Frame α))
  let t'9 := algo
  match t'9 with
  | Gen.engine.TmercAlgo.Evenden =>
    return (Gen.engine.classic_approx (α := α)) utm_frame
  | Gen.engine.TmercAlgo.Exact =>
    return (Gen.engine.classic_tmerc (α := α)) utm_frame
  | Gen.engine.TmercAlgo.Auto =>
    if (((Gen.engine.auto_is_exact_only (α := α)) (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) k0) = true) then
      return (Gen.engine.classic_tmerc (α := α)) utm_frame
    else
      match t'9 with
      | Gen.engine.TmercAlgo.Auto =>
        let t'14 ← exact' ()
        let t'15 ← approx ()
        return (Gen.engine.native_auto (α := α)) frame t'14 t'15 lam0 (500000.0 : α) y0 (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
      | _ =>
        throw default
  | _ =>
    match t'9 with
    | Gen.engine.TmercAlgo.Auto =>
      let t'17 ← exact' ()
      let t'18 ← approx ()
      return (Gen.engine.native_auto (α := α)) frame t'17 t'18 lam0 (500000.0 : α) y0 (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
    | _ =>
      throw default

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
