-- Written by formal/extract from src/info.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.info.s00
import ProjModel.Gen.iso19111.factory.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.info.database_init_info {α : Type} [Num α] (name : String) (origin : String) : Gen.info.InitInfo :=
  (let database := (Gen.iso19111.factory.DatabaseContext.create (α := α)).toOption; let lookup := fun (key : String) => (database.bind (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => (Gen.iso19111.factory.DatabaseContext.metadata (α := α) db (origin ++ "." ++ key)).toOption.join)).getD default; ({ name := name, filename := none, origin := origin, version := lookup "VERSION", lastupdate := lookup "DATE" } : Gen.info.InitInfo))

end ProjModel
