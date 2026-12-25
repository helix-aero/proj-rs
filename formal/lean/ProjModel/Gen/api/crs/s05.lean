-- Written by formal/extract from src/api/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.crs.s04
import ProjModel.Gen.api.error
import ProjModel.Gen.context.s04
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.api.crs.Crs.database {α : Type} [Num α] (self : (Gen.api.crs.Crs α)) : (Except Gen.api.error.Error (Gen.iso19111.factory.DatabaseContext α)) :=
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.Export ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.context.Context.database (α := α) self.context.legacy)

end ProjModel
