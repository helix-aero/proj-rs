-- Written by formal/extract from src/context.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.context.s01
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.context.Context.database {α : Type} [Num α] (self : Gen.context.Context) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatabaseContext α)) :=
  (let t'1 := Gen.context.Context.sqlite_vfs_name (α := α) self; match t'1 with | none => (Gen.iso19111.factory.DatabaseContext.create_with_auxiliary (α := α)) (Gen.context.Context.database_path (α := α) self) self.settings.auxiliary | some vfs => (if (self.settings.auxiliary.isEmpty = true) then ((Gen.iso19111.factory.DatabaseContext.open_with_vfs (α := α)) (Gen.context.Context.database_path (α := α) self) vfs) else (match t'1 with | some _ => .error (Gen.iso19111.model.FactoryError.Invalid "auxiliary databases with a SQLite VFS are not supported yet") | _ => default)) | _ => (match t'1 with | some _ => .error (Gen.iso19111.model.FactoryError.Invalid "auxiliary databases with a SQLite VFS are not supported yet") | _ => default))

end ProjModel
