-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s16
import ProjModel.Gen.height_axis
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.alternatives.s16
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s17
import ProjModel.Gen.network.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj_iso.s00
import ProjModel.Gen.proj_iso.s02
import ProjModel.Gen.proj_iso.s03
import ProjModel.Gen.proj_iso.s04
import ProjModel.Gen.proj_iso.s17
import ProjModel.Gen.proj_meta.s16
import ProjModel.Gen.projdb.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_iso.upward_pipeline_at {α : Type} [Num α] (from' : String) (to : String) (over : Gen.proj.ForceOver) (request : (Gen.iso19111.select.FacadeRequest α)) : (Option (Gen.proj_iso.IsoPipeline α)) := do
  let u_session := Gen.projdb.session (α := α)
  let moves := (Gen.proj_meta.changes_epoch (α := α)) from' to request.epochs
  if (((Rs.trim from') = (Rs.trim to)) ∧ (request.filter.accuracy.isNone = true)) ∧ (¬ (moves = true)) then
    match (Gen.proj_iso.null_offset_pipeline (α := α)) from' to request.epochs with
    | some pipeline =>
      return (← some pipeline)
    | _ =>
      pure ()
  let mut t'1 : (Gen.iso19111.select.FacadeCandidates α) := default
  let t'2 := (Gen.iso19111.select.facade_candidates (α := α)) from' to request
  match t'2 with
  | .ok candidates =>
    t'1 := candidates
  | .error (Gen.iso19111.model.FactoryError.Format message) =>
    if ((Rs.startsWith message (Rs.pStr "no operation from ")) = true) then
      return (← (Gen.proj_iso.null_offset_pipeline (α := α)) from' to request.epochs)
    else
      match t'2 with
      | .error _ =>
        return (← none)
      | _ =>
        return default
  | _ =>
    match t'2 with
    | .error _ =>
      return (← none)
    | _ =>
      return default
  let candidates := t'1
  let { items := items, first := first, source_axes := source_axes, target_axes := target_axes, first_axis := first_axis, source := source, target := target } := candidates
  let mut items := items
  let t'3 ← (Gen.proj_iso.sides (α := α)) source target
  let (source'4, target'5) := t'3
  for item in items do
    pure ()
  let reported := (Gen.proj_iso.reported_candidate (α := α)) items
  if over = Gen.proj.ForceOver.Yes then
    for t'7 in Rs.rangeI 0 (Int.ofNat items.size) do
      let t'10 := t'7
      match (Rs.idx items t'10).definition with
      | some definition =>
        let made := ((Gen.network.with_candidate_grids (α := α)) (fun (_ : Unit) => (Gen.engine.Operation.create_over (α := α)) definition over) : (Except Gen.engine.CreateError (Gen.engine.Operation α))).toOption
        items := Rs.setIdx items t'10 ({ (Rs.idx items t'10) with operation := some made } : (Gen.iso19111.alternatives.Item α))
      | _ =>
        pure ()
  let mut t'11 : (Gen.proj_iso.Route α) := default
  match Int.ofNat items.size with
  | 0 =>
    return (← none)
  | 1 =>
    let t'14 := items.back?
    items := items.pop
    let t'15 ← t'14
    let item := t'15
    if ¬ (item.instantiable = true) then
      return (← none)
    let t'16 ← Gen.iso19111.alternatives.Item.pipeline (α := α) item none
    t'11 := Gen.proj_iso.Route.Single t'16
  | _ =>
    t'11 := Gen.proj_iso.Route.Alternatives ((Gen.iso19111.alternatives.Alternatives.new (α := α)) items none request.policy source_axes target_axes first_axis)
  let route := t'11
  some ({ route := route, source := source'4, target := target'5, chosen := first, reported := reported, times := (Gen.proj_iso.Times.new (α := α)) request.epochs source'4 target'5 } : (Gen.proj_iso.IsoPipeline α))

@[nospecialize] def Gen.proj_iso.iso_pipeline_at {α : Type} [Num α] (from' : String) (to : String) (over : Gen.proj.ForceOver) (request : (Gen.iso19111.select.FacadeRequest α)) : (Option (Gen.proj_iso.IsoPipeline α)) := do
  let (source_height, from''1) := (Gen.height_axis.HeightAxis.split (α := α)) from'
  let (target_height, to'2) := (Gen.height_axis.HeightAxis.split (α := α)) to
  let t'3 ← (Gen.proj_iso.upward_pipeline_at (α := α)) from''1 to'2 over request
  let pipeline := t'3
  some ({ pipeline with source := Gen.proj_iso.Side.with_height (α := α) pipeline.source source_height, target := Gen.proj_iso.Side.with_height (α := α) pipeline.target target_height } : (Gen.proj_iso.IsoPipeline α))

end ProjModel
