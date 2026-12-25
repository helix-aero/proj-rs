-- Written by formal/extract from src/api/catalog.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.catalog.s00
import ProjModel.Gen.api.catalog.s01
import ProjModel.Gen.api.catalog.s04
import ProjModel.Gen.api.error
import ProjModel.Gen.context.s04
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.api.catalog.CrsCatalog.list {α : Type} [Num α] (self : (Gen.api.catalog.CrsCatalog α)) (filter : Gen.api.catalog.CrsFilter) : (Except Gen.api.error.Error (Array (Gen.api.catalog.CrsEntry α))) := do
  let t'1 ← Except.mapError (fun x => (Gen.api.catalog.database_error (α := α)) ((Gen.iso19111.model.FactoryError.fmt (α := α) x "").toOption.getD "")) (Gen.context.Context.database (α := α) self.context.legacy)
  let db := t'1
  let authority : String := filter.authority.getD default
  let t'2 ← Except.mapError (fun x => (Gen.api.catalog.database_error (α := α)) ((Gen.iso19111.model.FactoryError.fmt (α := α) x "").toOption.getD "")) (Gen.iso19111.factory.AuthorityFactory.get_crs_info_list (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority))
  let rows := t'2
  return (rows.filter (fun (row : (Gen.iso19111.factory.CrsInfo α)) => Gen.api.catalog.CrsFilter.keeps (α := α) filter row)).map (Gen.api.catalog.entry_from_row (α := α))

end ProjModel
