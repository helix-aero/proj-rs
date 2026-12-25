-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projstring.pipeline_reads_as_operation {α : Type} [Num α] (definition : String) : Bool := Id.run do
  let tokens := (Gen.iso19111.projstring.keys_read_by_proj (α := α)) definition ((Gen.iso19111.projstring.proj_tokens (α := α)) definition)
  if ¬ ((match (Gen.iso19111.projstring.krovak_from_pipeline (α := α)) tokens with | .ok none => true | _ => false) = true) then
    return false
  return match (Gen.iso19111.projstring.pipeline_crs (α := α)) definition with | .error (Gen.iso19111.model.FactoryError.Invalid text) => (if (text = (Gen.iso19111.projstring.UNSUPPORTED_PIPELINE_CRS (α := α) : String)) then true else (match (Gen.iso19111.projstring.pipeline_crs (α := α)) definition with | _ => false)) | _ => (match (Gen.iso19111.projstring.pipeline_crs (α := α)) definition with | _ => false)

end ProjModel
