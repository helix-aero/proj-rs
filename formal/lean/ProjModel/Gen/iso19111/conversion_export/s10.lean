-- Written by formal/extract from src/iso19111/conversion_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.conversion_export.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.transform_export.s00
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03
import ProjModel.Gen.iso19111.transform_export.s09

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.conversion_export.export_body {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  let t'1 := Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)
  match t'1 with
  | "9621" =>
    let t'4 := Gen.iso19111.transform_export.similarity_steps (α := α) (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) (Gen.iso19111.model.Conversion.parameters' (α := α) conversion) formatter
    formatter := t'4
    return (true, formatter)
  | "9624" =>
    let t'7 := Gen.iso19111.transform_export.affine_steps (α := α) (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) (Gen.iso19111.model.Conversion.parameters' (α := α) conversion) formatter
    formatter := t'7
    return (true, formatter)
  | "1068" =>
    let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
    formatter := t'10
    let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" "1,2,-3"
    formatter := t'12
    return (true, formatter)
  | "1104" =>
    let t'14 ← (Gen.iso19111.conversion_export.vertical_unit_factor (α := α)) source target
    let t'16 := Gen.iso19111.transform_export.export_vertical_unit_factor (α := α) t'14 formatter
    formatter := t'16
    return (true, formatter)
  | "9843" | "9844" =>
    let t'19 ← Gen.iso19111.transform_export.axis_order_reversal (α := α) source target formatter
    formatter := t'19
    return (true, formatter)
  | "9616" =>
    let t'22 ← Gen.iso19111.transform_export.vertical_offset (α := α) (Gen.iso19111.model.Conversion.parameters' (α := α) conversion) source target formatter
    formatter := t'22
    return (true, formatter)
  | "1046" =>
    let t'25 ← Gen.iso19111.transform_export.vertical_offset_and_slope (α := α) (Gen.iso19111.model.Conversion.parameters' (α := α) conversion) source target formatter
    formatter := t'25
    return (true, formatter)
  | "9602" =>
    let t'28 ← Gen.iso19111.transform_export.geographic_geocentric (α := α) source target formatter
    formatter := t'28
    return (true, formatter)
  | "1069" =>
    let factor := (((Gen.iso19111.model.Conversion.parameters' (α := α) conversion).find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide ((Gen.iso19111.model.Parameter.epsg_code (α := α) parameter) = (1051 : Int)))).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Measure measure => some (Gen.iso19111.model.Measure.si_value (α := α) measure) | _ => none)).getD (0.0 : α)
    let t'31 := Gen.iso19111.transform_export.change_vertical_unit_by_factor (α := α) factor formatter
    formatter := t'31
    return (true, formatter)
  | _ =>
    if ((Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) = (Gen.iso19111.transform_export.METHOD_AFFINE_3D (α := α) : String)) then
      let t'33 := Gen.iso19111.transform_export.affine_3d_steps (α := α) (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) (Gen.iso19111.model.Conversion.parameters' (α := α) conversion) formatter
      formatter := t'33
      return (true, formatter)
    else
      match t'1 with
      | _ =>
        return (false, formatter)

end ProjModel
