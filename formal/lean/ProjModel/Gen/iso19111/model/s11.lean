-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.conversion_export.s03
import ProjModel.Gen.iso19111.conversion_export.s05
import ProjModel.Gen.iso19111.conversion_export.s10
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.Conversion.export_steps {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let (source, target) := if self.inverted = true then (Gen.iso19111.model.Conversion.target_crs (α := α) self, Gen.iso19111.model.Conversion.source_crs (α := α) self) else (Gen.iso19111.model.Conversion.source_crs (α := α) self, Gen.iso19111.model.Conversion.target_crs (α := α) self)
  if ((Gen.iso19111.transform_export.is_geographic_offset (α := α)) self) = true then
    let (some source'1, some target'2) := (source, target)
      | throw (Gen.iso19111.model.FactoryError.Format "a conversion step of a concatenated operation has no PROJ string in this crate")
    if self.inverted = true then
      let t'4 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
      formatter := t'4
    let t'6 ← Gen.iso19111.transform_export.geographic_offsets (α := α) self source'1 target'2 formatter
    formatter := t'6
    if self.inverted = true then
      let t'8 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
      formatter := t'8
    return formatter
  if self.inverted = true then
    let t'10 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'10
  let (t'11, t'12) ← Gen.iso19111.conversion_export.export_proj_based (α := α) self source target formatter
  formatter := t'12
  let mut t'13 : Bool := t'11
  if ¬ t'13 then
    let (t'14, t'15) ← Gen.iso19111.conversion_export.export_body (α := α) self source target formatter
    formatter := t'15
    t'13 := t'14
  if ¬ (t'13 = true) then
    let (some source'23, some target'24) := (source, target)
      | if (source.isNone = true) ∧ (target.isNone = true) then
          let t'16 ← Gen.iso19111.model.Conversion.export_to_proj_string (α := α) self
          let text := t'16
          let t'18 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter text
          formatter := t'18
          if self.inverted = true then
            let t'20 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
            formatter := t'20
          return formatter
        if self.inverted = true then
          let t'22 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
          formatter := t'22
        throw (Gen.iso19111.model.FactoryError.Format "a conversion step of a concatenated operation has no PROJ string in this crate")
    let (t'25, t'26) ← Gen.iso19111.conversion_export.export_proj_method (α := α) self source'23 target'24 formatter
    formatter := t'26
    if ¬ (t'25 = true) then
      let t'28 ← Gen.iso19111.conversion_export.export_projection (α := α) source'23 target'24 formatter
      formatter := t'28
  if self.inverted = true then
    let t'30 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'30
  return formatter

@[nospecialize] def Gen.iso19111.model.Conversion.export_pipeline {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut formatter := (Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[]
  let t'2 ← Gen.iso19111.model.Conversion.export_steps (α := α) self formatter
  formatter := t'2
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter lines

end ProjModel
