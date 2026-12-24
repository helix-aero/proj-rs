-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s11
import ProjModel.Gen.iso19111.pipeline.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.transform_export.export_operation_steps {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let t'4 := Gen.iso19111.model.Transformation.export_steps (α := α) transformation formatter
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let t'8 := Gen.iso19111.model.ConcatenatedOperation.export_steps (α := α) concatenated formatter
    match t'8 with
    | .ok t'7 =>
      formatter := t'7
    | .error _ => pure ()
    Except.map (fun _ => ()) t'8
    return formatter
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let t'12 := Gen.iso19111.model.Conversion.export_steps (α := α) conversion formatter
    match t'12 with
    | .ok t'11 =>
      formatter := t'11
    | .error _ => pure ()
    Except.map (fun _ => ()) t'12
    return formatter

end ProjModel
