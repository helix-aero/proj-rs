-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.transform_export.s00
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.transform_export.vertical_pair {α : Type} [Num α] (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) :=
  (let (source'2, target'3) := (let t'1 := (source, target); match t'1 with | (some (Gen.iso19111.model.Crs.Compound source_crs), some (Gen.iso19111.model.Crs.Compound target_crs)) => (if (((Option.map (fun (left : (Gen.iso19111.model.Crs α)) => (Option.map (fun (right : (Gen.iso19111.model.Crs α)) => Gen.iso19111.model.Crs.is_equivalent_to (α := α) left right) (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) target_crs) 0)).getD false) (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) source_crs) 0)).getD false) = true) then (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) source_crs) (1 : Int), Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) target_crs) (1 : Int)) else (match t'1 with | other => other)) | _ => (match t'1 with | other => other)); match ((Gen.iso19111.transform_export.vertical_axis (α := α)) source'2, (Gen.iso19111.transform_export.vertical_axis (α := α)) target'3) with | (some source'4, some target'5) => .ok (source'4, target'5) | _ => .error (Gen.iso19111.model.FactoryError.Format "Can apply Vertical offset only to VerticalCRS"))

@[nospecialize] def Gen.iso19111.transform_export.vertical_offset {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'1 ← (Gen.iso19111.transform_export.vertical_pair (α := α)) source target
  let (source'2, target'3) := t'1
  let t'5 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'5
  let t'7 := Gen.iso19111.transform_export.linear_unit_convert (α := α) (Gen.iso19111.model.Axis.unit' (α := α) source'2) formatter
  formatter := t'7
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'9
  if (Gen.iso19111.model.Axis.direction' (α := α) source'2) ≠ (Gen.iso19111.model.Axis.direction' (α := α) target'3) then
    let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
    formatter := t'11
    let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" "1,2,-3"
    formatter := t'13
  let offset := (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) ((Gen.iso19111.transform_export.measure_in (α := α)) parameters (8603 : Int))).getD (0.0 : α)
  if ¬ Num.eq offset (0.0 : α) then
    let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "geogoffset"
    formatter := t'15
    let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dh" offset
    formatter := t'17
  let t'19 := Gen.iso19111.transform_export.linear_unit_convert (α := α) (Gen.iso19111.model.Axis.unit' (α := α) target'3) formatter
  formatter := t'19
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.vertical_offset_and_slope {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.iso19111.model.FactoryError.Format "Can apply Vertical offset and slope only to VerticalCRS") ((Gen.iso19111.transform_export.vertical_pair (α := α)) source target)
  let (source'2, target'3) := t'1
  let degree := (Num.pi : α) / (180.0 : α)
  let si := fun (code : Int) => (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) ((Gen.iso19111.transform_export.measure_in (α := α)) parameters code)).getD (0.0 : α)
  let t'5 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'5
  let t'7 := Gen.iso19111.transform_export.linear_unit_convert (α := α) (Gen.iso19111.model.Axis.unit' (α := α) source'2) formatter
  formatter := t'7
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "vertoffset"
  formatter := t'11
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "lat_0" ((si (8617 : Int)) / degree)
  formatter := t'13
  let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "lon_0" ((si (8618 : Int)) / degree)
  formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dh" (si (8603 : Int))
  formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "slope_lat" ((si (8730 : Int)) / (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
  formatter := t'19
  let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "slope_lon" ((si (8731 : Int)) / (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
  formatter := t'21
  let t'23 := Gen.iso19111.transform_export.linear_unit_convert (α := α) (Gen.iso19111.model.Axis.unit' (α := α) target'3) formatter
  formatter := t'23
  return formatter

end ProjModel
