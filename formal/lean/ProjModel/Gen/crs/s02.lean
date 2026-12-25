-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.projdb.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.create_error {α : Type} [Num α] (error : Gen.engine.CreateError) : Gen.proj.ProjCreateError :=
  Gen.proj.ProjCreateError.ProjError ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")

@[nospecialize] def Gen.crs.db_fail {α : Type} [Num α] (error : Gen.projdb.DbFail) : Gen.proj.ProjCreateError :=
  (let message := match error with | Gen.projdb.DbFail.Open message => message | Gen.projdb.DbFail.Sql error'1 => Gen.outside.SqlError.to_string (α := α) error'1; Gen.proj.ProjCreateError.ProjError message)

@[nospecialize] def Gen.crs.pipeline_error {α : Type} [Num α] (error : Gen.projdb.DbFail) : Gen.engine.CreateError :=
  (let text := match error with | Gen.projdb.DbFail.Open message => message | Gen.projdb.DbFail.Sql error'1 => Gen.outside.SqlError.to_string (α := α) error'1; if (Rs.contains text (Rs.pStr "grid step")) = true then (Gen.engine.CreateError.Unsupported "grid") else (Gen.engine.CreateError.Unsupported "crs"))

end ProjModel
