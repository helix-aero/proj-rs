-- Written by formal/extract from src/iso19111/conversion_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.pipeline.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.conversion_export.ingest {α : Type} [Num α] (steps : (Array String)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  for step in steps do
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter step
    formatter := t'2
  return formatter

end ProjModel
