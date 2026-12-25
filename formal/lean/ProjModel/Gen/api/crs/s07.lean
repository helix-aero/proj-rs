-- Written by formal/extract from src/api/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.crs.s04
import ProjModel.Gen.api.crs.s05
import ProjModel.Gen.api.error
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.api.crs.Crs.to_proj_string {α : Type} [Num α] (self : (Gen.api.crs.Crs α)) : (Except Gen.api.error.Error String) := do
  let t'1 ← Gen.api.crs.Crs.database (α := α) self
  let db := t'1
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.Export ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.model.Crs.export_to_proj_string_with_database (α := α) self.object db)

end ProjModel
