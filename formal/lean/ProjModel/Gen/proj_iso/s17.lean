-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s03
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s01
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.alternatives.s16
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s16
import ProjModel.Gen.proj.raw.s01
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj_iso.s00
import ProjModel.Gen.proj_iso.s01
import ProjModel.Gen.proj_iso.s02
import ProjModel.Gen.proj_iso.s03
import ProjModel.Gen.proj_iso.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_iso.null_offset_pipeline {α : Type} [Num α] (from' : String) (to : String) (epochs : ((Option α) × (Option α))) : (Option (Gen.proj_iso.IsoPipeline α)) := do
  let t'1 ← ((Gen.iso19111.select.same_datum_noop (α := α)) from' to).toOption
  let choice := t'1
  let (source, target) := (choice.source, choice.target)
  let t'2 ← ((Gen.proj_iso.horizontal_part (α := α)) source).filter (fun (crs : (Gen.iso19111.model.Crs α)) => (Gen.proj_iso.is_horizontal (α := α)) crs)
  let source_horizontal := t'2
  let t'3 ← ((Gen.proj_iso.horizontal_part (α := α)) target).filter (fun (crs : (Gen.iso19111.model.Crs α)) => (Gen.proj_iso.is_horizontal (α := α)) crs)
  let target_horizontal := t'3
  let years := match epochs with | (some year, none) | (none, some year) => some (year, year) | (some first, some last) => some (first, last) | (none, none) => none
  let years'4 := years.filter (fun (_ : (α × α)) => !(match source_horizontal with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic _) => true | _ => false))
  let definition := match years'4 with | some (first, last) => (Gen.proj_iso.with_epoch_steps (α := α)) choice.definition ((Gen.proj_iso.format_year (α := α)) first, (Gen.proj_iso.format_year (α := α)) last) | none => choice.definition
  let t'5 ← ((Gen.engine.Operation.create (α := α)) definition).toOption
  let operation := t'5
  let offset := (Gen.iso19111.factory.with_epochs (α := α)) choice.operation epochs.1 epochs.2
  let (source'6, target'7) := ((Gen.proj_iso.Side.of (α := α)) source_horizontal, (Gen.proj_iso.Side.of (α := α)) target_horizontal)
  some ({ route := Gen.proj_iso.Route.Single operation, source := source'6, target := target'7, chosen := offset, reported := some ({ operation := offset, definition := definition } : (Gen.proj_iso.Reported α)), times := (Gen.proj_iso.Times.new (α := α)) epochs source'6 target'7 } : (Gen.proj_iso.IsoPipeline α))

@[nospecialize] def Gen.proj_iso.IsoPipeline.run {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.proj.raw.PairError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  match self.route with
  | Gen.proj_iso.Route.Single operation =>
    let done := match way with | Gen.proj.Direction.Forward => Gen.engine.Operation.forward (α := α) operation coord | Gen.proj.Direction.Inverse => Gen.engine.Operation.inverse (α := α) operation coord
    if done.toOption.isNone = true then
      match Gen.engine.Operation.failure_message (α := α) operation coord way with
      | some text =>
        log := log.push ((Gen.iso19111.alternatives.LogLine.error (α := α)) text)
      | _ =>
        pure ()
    let t'2 ← Except.mapError Gen.proj.raw.PairError.Step done
    return (t'2, log)
  | Gen.proj_iso.Route.Alternatives alternatives =>
    let t'6 := Gen.iso19111.alternatives.Alternatives.transform_logged (α := α) alternatives coord way log
    match t'6 with
    | .ok (t'4, t'5) =>
      log := t'5
    | .error _ => pure ()
    let done := Except.map (fun x => x.1) t'6
    match done with
    | .error (Gen.iso19111.alternatives.AlternativeError.MissingGrid message) =>
      log := log.push ((Gen.iso19111.alternatives.LogLine.error (α := α)) message)
    | _ =>
      pure ()
    let t'10 ← Except.mapError (fun (error : Gen.iso19111.alternatives.AlternativeError) => match error with | Gen.iso19111.alternatives.AlternativeError.MissingGrid _ => Gen.proj.raw.PairError.NoOperation | Gen.iso19111.alternatives.AlternativeError.NoOperation => Gen.proj.raw.PairError.Step Gen.engine.TransformError.OutsideDomain | Gen.iso19111.alternatives.AlternativeError.Network => Gen.proj.raw.PairError.Step Gen.engine.TransformError.NetworkUnavailable | Gen.iso19111.alternatives.AlternativeError.Fallback error'9 => Gen.proj.raw.PairError.Step error'9) done
    return (t'10, log)

@[nospecialize] def Gen.proj_iso.IsoPipeline.map_undated {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.proj.raw.PairError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  let (from', to) := match way with | Gen.proj.Direction.Forward => (self.source, self.target) | Gen.proj.Direction.Inverse => (self.target, self.source)
  let (t'1, t'2) ← Gen.proj_iso.IsoPipeline.run (α := α) self (Gen.proj_iso.Side.in_pipeline_order (α := α) from' coord) way log
  log := t'2
  let out := t'1
  return (Gen.proj_iso.Side.in_pipeline_order (α := α) to out, log)

@[nospecialize] def Gen.proj_iso.IsoPipeline.map_logged {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.proj.raw.PairError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  let t'3 := Gen.proj_iso.IsoPipeline.map_undated (α := α) self (Gen.proj_iso.IsoPipeline.at_epoch (α := α) self coord) way log
  match t'3 with
  | .ok (t'1, t'2) =>
    log := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, log)

@[nospecialize] def Gen.proj_iso.IsoPipeline.map_dated {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'3 := Gen.proj_iso.IsoPipeline.map_logged (α := α) self coord way #[]
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  let t'4 ← Except.mapError (Gen.proj_iso.step_error (α := α)) (Except.map (fun x => x.1) t'3)
  let out := t'4
  return ({ out with t := (Gen.proj_iso.IsoPipeline.normalized_time (α := α) self way).getD out.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.proj_iso.IsoPipeline.map {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if self.times.isSome = true then
    return (← Gen.proj_iso.IsoPipeline.map_dated (α := α) self coord way)
  let t'3 := Gen.proj_iso.IsoPipeline.map_undated (α := α) self coord way #[]
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  Except.mapError (Gen.proj_iso.step_error (α := α)) (Except.map (fun x => x.1) t'3)

@[nospecialize] def Gen.proj_iso.IsoPipeline.has_inverse {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : Bool := Id.run do
  let saved := match self.route with | Gen.proj_iso.Route.Alternatives alternatives => some (Gen.iso19111.alternatives.Alternatives.save_state (α := α) alternatives) | Gen.proj_iso.Route.Single _ => none
  let mut log : (Array Gen.iso19111.alternatives.LogLine) := #[]
  let t'3 := Gen.proj_iso.IsoPipeline.run (α := α) self ((Gen.engine.Coord.xy (α := α)) (0.0 : α) (0.0 : α)) Gen.proj.Direction.Inverse log
  match t'3 with
  | .ok (t'1, t'2) =>
    log := t'2
  | .error _ => pure ()
  let probe := Except.map (fun x => x.1) t'3
  match (self.route, saved) with
  | (Gen.proj_iso.Route.Alternatives alternatives, some saved'4) =>
    pure ()
  | _ =>
    pure ()
  return !(match probe with | .error (Gen.proj.raw.PairError.Step Gen.engine.TransformError.NoInverse) => true | _ => false)

@[nospecialize] def Gen.proj_iso.IsoPipeline.map_batch {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (coords : (Array (Gen.engine.Coord α))) (way : Gen.proj.Direction) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match self.route with
  | Gen.proj_iso.Route.Single operation =>
    let (from', to) := match way with | Gen.proj.Direction.Forward => (self.source, self.target) | Gen.proj.Direction.Inverse => (self.target, self.source)
    if self.times.isSome = true then
      for t'3 in Rs.rangeI 0 (Int.ofNat coords.size) do
        let t'6 := t'3
        coords := Rs.setIdx coords t'6 (Gen.proj_iso.IsoPipeline.at_epoch (α := α) self (Rs.idx coords t'6))
    for t'8 in Rs.rangeI 0 (Int.ofNat coords.size) do
      let t'11 := t'8
      coords := Rs.setIdx coords t'11 (Gen.proj_iso.Side.in_pipeline_order (α := α) from' (Rs.idx coords t'11))
    match way with
    | Gen.proj.Direction.Forward =>
      let (t'14, t'15) := Gen.engine.Operation.forward_batch (α := α) operation coords failed
      coords := t'14
      failed := t'15
    | Gen.proj.Direction.Inverse =>
      let (t'18, t'19) := Gen.engine.Operation.inverse_batch (α := α) operation coords failed
      coords := t'18
      failed := t'19
    for t'21 in Rs.rangeI 0 (Int.ofNat coords.size) do
      let t'24 := t'21
      coords := Rs.setIdx coords t'24 (Gen.proj_iso.Side.in_pipeline_order (α := α) to (Rs.idx coords t'24))
    match Gen.proj_iso.IsoPipeline.normalized_time (α := α) self way with
    | some time =>
      for t'26 in Rs.rangeI 0 (Int.ofNat coords.size) do
        let t'29 := t'26
        coords := Rs.setIdx coords t'29 ({ (Rs.idx coords t'29) with t := time } : (Gen.engine.Coord α))
    | _ =>
      pure ()
  | Gen.proj_iso.Route.Alternatives _ =>
    for t'32 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
      let t'35 := t'32
      let t'38 := t'32
      if (Rs.idx failed t'38).isNone = true then
        match Gen.proj_iso.IsoPipeline.map (α := α) self (Rs.idx coords t'35) way with
        | .ok out =>
          coords := Rs.setIdx coords t'35 out
        | .error error =>
          failed := Rs.setIdx failed t'38 (some error)
  return (coords, failed)

end ProjModel
