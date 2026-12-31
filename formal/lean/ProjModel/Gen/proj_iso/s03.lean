-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.height_axis
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.normalize.s02
import ProjModel.Gen.proj_iso.s00
import ProjModel.Gen.proj_iso.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_iso.swaps_for_visualization {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  (Option.map (Gen.iso19111.normalize.must_axis_order_be_switched (α := α)) (((Gen.proj_iso.horizontal_part (α := α)) crs).filter (fun (part : (Gen.iso19111.model.Crs α)) => (Gen.proj_iso.is_horizontal (α := α)) part))).getD false

@[nospecialize] def Gen.proj_iso.Side.of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Gen.proj_iso.Side :=
  (let lead := if ((Gen.iso19111.normalize.must_axis_order_be_switched (α := α)) crs) = true then Gen.proj_iso.Lead.LatOrNorthing else Gen.proj_iso.Lead.LonOrEasting; ({ lead := lead, geographic := (Gen.proj_iso.is_geographic (α := α)) crs, height := Gen.height_axis.HeightAxis.Up } : Gen.proj_iso.Side))

@[nospecialize] def Gen.proj_iso.sides {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.proj_iso.Side × Gen.proj_iso.Side)) := do
  let side := fun (crs : (Gen.iso19111.model.Crs α)) => Option.map (Gen.proj_iso.Side.of (α := α)) (((Gen.proj_iso.horizontal_part (α := α)) crs).filter (fun (crs'1 : (Gen.iso19111.model.Crs α)) => (Gen.proj_iso.is_horizontal (α := α)) crs'1))
  match (source, target) with
  | (Gen.iso19111.model.Crs.Vertical _, Gen.iso19111.model.Crs.Vertical _) =>
    some ((Gen.proj_iso.Side.VERTICAL (α := α) : Gen.proj_iso.Side), (Gen.proj_iso.Side.VERTICAL (α := α) : Gen.proj_iso.Side))
  | (Gen.iso19111.model.Crs.Vertical _, _) =>
    Option.map (fun (side'2 : Gen.proj_iso.Side) => (side'2, side'2)) (side target)
  | (_, Gen.iso19111.model.Crs.Vertical _) =>
    Option.map (fun (side'3 : Gen.proj_iso.Side) => (side'3, side'3)) (side source)
  | _ =>
    let t'4 ← side source
    let t'5 ← side target
    some (t'4, t'5)

end ProjModel
