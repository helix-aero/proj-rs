-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.conversion_export.s03
import ProjModel.Gen.iso19111.conversion_export.s05
import ProjModel.Gen.iso19111.conversion_export.s10
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.model.Conversion.export_steps {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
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

def Gen.iso19111.model.Conversion.export_pipeline {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut formatter := (Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[]
  let t'2 ← Gen.iso19111.model.Conversion.export_steps (α := α) self formatter
  formatter := t'2
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter lines

def Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_tmerc {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines) (tmerc : Gen.iso19111.pipeline.TmercExport) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 ← (Gen.iso19111.select.proj_grid_names (α := α)) self db
  let names := t'1
  let mut formatter := Gen.iso19111.pipeline.PipelineFormatter.with_tmerc (α := α) (Gen.iso19111.pipeline.PipelineFormatter.with_grid_steps (α := α) ((Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) names)) tmerc
  match self with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let t'4 ← Gen.iso19111.model.Transformation.export_steps (α := α) transformation formatter
    formatter := t'4
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let t'7 ← Gen.iso19111.model.ConcatenatedOperation.export_steps (α := α) concatenated formatter
    formatter := t'7
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let t'10 ← Gen.iso19111.model.Conversion.export_steps (α := α) conversion formatter
    formatter := t'10
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter lines

def Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_tmerc (α := α) self db lines Gen.iso19111.pipeline.TmercExport.Exact

def Gen.iso19111.model.CoordinateOperation.is_proj_instantiable {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (known : Gen.iso19111.factory.GridAvailabilityUse) : Bool := Id.run do
  if (Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) self db Gen.iso19111.pipeline.ProjLines.Single).toOption.isNone = true then
    return false
  return (Option.map (fun (grids : (Array Gen.iso19111.factory.GridDescription)) => grids.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available || (Rs.startsWith grid.short_name (Rs.pChar '@')))) (Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) self db known).toOption).getD false

end ProjModel
