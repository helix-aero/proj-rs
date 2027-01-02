-- Written by formal/extract from src/api/context.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.catalog.s00
import ProjModel.Gen.api.catalog.s04
import ProjModel.Gen.api.context.s02
import ProjModel.Gen.api.context.s03
import ProjModel.Gen.api.error
import ProjModel.Gen.api.metadata
import ProjModel.Gen.context.s01
import ProjModel.Gen.context.s04
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.api.context.Context.crs_catalog {α : Type} [Num α] (self : (Gen.api.context.Context α)) : (Gen.api.catalog.CrsCatalog α) :=
  ({ context := self } : (Gen.api.catalog.CrsCatalog α))

@[nospecialize] def Gen.api.context.Context.database_metadata {α : Type} [Num α] (self : (Gen.api.context.Context α)) : (Except Gen.api.error.Error Gen.api.metadata.DatabaseMetadata) := do
  let t'1 ← Except.mapError (fun x => (Gen.api.catalog.database_error (α := α)) ((Gen.iso19111.model.FactoryError.fmt (α := α) x "").toOption.getD "")) (Gen.context.Context.database (α := α) self.legacy)
  let db := t'1
  let value := fun (key : String) => Except.mapError (fun x => (Gen.api.catalog.database_error (α := α)) ((Gen.iso19111.model.FactoryError.fmt (α := α) x "").toOption.getD "")) (Gen.iso19111.factory.DatabaseContext.metadata (α := α) db key)
  let number := (fun (key : String) => (do
          let t'2 ← value key
          return t'2.bind (fun (text : String) => (Rs.parseInt 0 (2 ^ 32 - 1) text).toOption)))
  let t'3 ← number "DATABASE.LAYOUT.VERSION.MAJOR"
  let t'4 ← number "DATABASE.LAYOUT.VERSION.MINOR"
  let t'5 ← value "EPSG.VERSION"
  let t'6 ← value "PROJ.VERSION"
  let t'7 ← value "PROJ_DATA.VERSION"
  return ({ layout_version := t'3.bind fun x => t'4.map fun y => (x, y), epsg_version := t'5, proj_version := t'6, proj_data_version := t'7 } : Gen.api.metadata.DatabaseMetadata)

@[nospecialize] def Gen.api.context.ContextBuilder.build {α : Type} [Num α] (self : Gen.api.context.ContextBuilder) : (Gen.api.context.Context α) := Id.run do
  let mut net := if self.hermetic = true then ((Gen.network.GridContext.hermetic' (α := α)) self.search_paths self.user_directory) else ((Gen.network.GridContext.load_with (α := α)) self.search_paths self.user_directory)
  net := ({ net with enabled := self.network } : (Gen.network.GridContext α))
  net := ({ net with cache_enabled := self.cache } : (Gen.network.GridContext α))
  match self.endpoint with
  | some endpoint =>
    net := ({ net with endpoint := endpoint } : (Gen.network.GridContext α))
  | _ =>
    pure ()
  return ({ legacy := self.legacy, net := net } : (Gen.api.context.Context α))

@[nospecialize] def Gen.api.context.Context.default' {α : Type} [Num α] : (Gen.api.context.Context α) :=
  Gen.api.context.ContextBuilder.build (α := α) (Gen.api.context.Context.builder (α := α))

@[nospecialize] def Gen.api.context.Context.from_environment {α : Type} [Num α] : (Gen.api.context.Context α) :=
  ({ legacy := Gen.context.Context.new (α := α), net := Gen.network.GridContext.load (α := α) } : (Gen.api.context.Context α))

end ProjModel
