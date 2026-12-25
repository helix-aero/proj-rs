-- Written by formal/extract from src/iso19111/conversion_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.conversion_export.s01
import ProjModel.Gen.iso19111.conversion_export.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.projstring.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.conversion_export.export_projection {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let (source'1, target'2) := ((Gen.iso19111.conversion_export.horizontal_component (α := α)) source, (Gen.iso19111.conversion_export.horizontal_component (α := α)) target)
  if (match source'1 with | Gen.iso19111.model.Crs.Projected _ => true | _ => false) = true then
    let t'4 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'4
    let t'5 ← (Gen.iso19111.projstring.projection_steps (α := α)) target'2 source'1
    let t'7 := Gen.iso19111.conversion_export.ingest (α := α) t'5 formatter
    formatter := t'7
    let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'9
  else
    let t'10 ← (Gen.iso19111.projstring.projection_steps (α := α)) source'1 target'2
    let t'12 := Gen.iso19111.conversion_export.ingest (α := α) t'10 formatter
    formatter := t'12
  return formatter

end ProjModel
