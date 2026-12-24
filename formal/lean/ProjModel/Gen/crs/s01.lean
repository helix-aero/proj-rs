-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.outside
import ProjModel.Gen.proj.s00
import ProjModel.Gen.projdb

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.crs.init_section_from_text {α : Type} [Num α] (text : String) (section' : String) : (Except Gen.engine.CreateError String) := do
  let header := "<" ++ section' ++ ">"
  let mut lines := (Rs.lines text).map (Gen.crs.chomp_init_line (α := α))
  let t'1 ← Rs.okOr (lines.findSome? (fun (line : String) => Rs.stripPrefix line (Rs.pStr header))) (Gen.engine.CreateError.IllegalValue "init")
  let first := t'1
  let mut body := first
  for line in lines do
    if (Rs.contains body (Rs.pChar '<')) = true then
      break
    body := body.push ' '
    body := body ++ line
  let body'2 : String := (Rs.getO (Rs.split body (Rs.pChar '<')) 0).getD default
  return Rs.join (Rs.words body'2) " "

def Gen.crs.create_error {α : Type} [Num α] (error : Gen.engine.CreateError) : Gen.proj.ProjCreateError :=
  Gen.proj.ProjCreateError.ProjError ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")

def Gen.crs.db_fail {α : Type} [Num α] (error : Gen.projdb.DbFail) : Gen.proj.ProjCreateError :=
  (let message := match error with | Gen.projdb.DbFail.Open message => message | Gen.projdb.DbFail.Sql error'1 => Gen.outside.SqlError.to_string (α := α) error'1; Gen.proj.ProjCreateError.ProjError message)

opaque Gen.crs.check_topocentric {α : Type} [Num α] (a0 : String) : (Except Gen.proj.ProjCreateError Unit)

def Gen.crs.pipeline_error {α : Type} [Num α] (error : Gen.projdb.DbFail) : Gen.engine.CreateError :=
  (let text := match error with | Gen.projdb.DbFail.Open message => message | Gen.projdb.DbFail.Sql error'1 => Gen.outside.SqlError.to_string (α := α) error'1; if (Rs.contains text (Rs.pStr "grid step")) = true then (Gen.engine.CreateError.Unsupported "grid") else (Gen.engine.CreateError.Unsupported "crs"))

def Gen.crs.epsg_pipeline {α : Type} [Num α] (source : String) (target : String) : (Except Gen.engine.CreateError (String × Bool)) := do
  let t'1 ← Rs.okOr ((Gen.crs.authority_code (α := α)) (Rs.trim source)) (Gen.engine.CreateError.Unsupported "authority string")
  let source'2 := t'1
  let t'3 ← Rs.okOr ((Gen.crs.authority_code (α := α)) (Rs.trim target)) (Gen.engine.CreateError.Unsupported "authority string")
  let target'4 := t'3
  Except.mapError (Gen.crs.pipeline_error (α := α)) ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (Gen.crs.pipeline_of (α := α)) connection source'2 target'4) : (Except Gen.projdb.DbFail (String × Bool)))

end ProjModel
