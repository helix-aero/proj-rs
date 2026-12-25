-- Written by formal/extract from src/projections/models/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.deformation.s00
import ProjModel.Gen.projections.models.horner.s00
import ProjModel.Gen.projections.models.tinshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "deformation" => some (Gen.projections.models.deformation.keys (α := α)) | "defmodel" => some (Gen.projections.models.defmodel.keys (α := α)) | "tinshift" => some (Gen.projections.models.tinshift.keys (α := α)) | "horner" => some (Gen.projections.models.horner.keys (α := α)) | _ => none

end ProjModel
