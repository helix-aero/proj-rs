-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.errno
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.proj.area_of_interest {α : Type} [Num α] (area : (Option (Gen.proj.Area α))) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← area
  let area'2 := t'1
  ((Gen.iso19111.model.BoundingBox.create (α := α)) area'2.west area'2.south area'2.east area'2.north).toOption

def Gen.proj.Proj.facade_error {α : Type} [Num α] (error : Gen.engine.TransformError) (report : Gen.proj.Report) : Gen.proj.ProjError := Id.run do
  if error = Gen.engine.TransformError.NetworkUnavailable then
    return Gen.proj.ProjError.Network
  let message := match error with | Gen.engine.TransformError.InvalidCoord => "Invalid coordinate" | other => (Gen.engine.TransformError.fmt (α := α) other "").toOption.getD ""
  match report with
  | Gen.proj.Report.Projection =>
    return Gen.proj.ProjError.Projection message
  | Gen.proj.Report.Conversion =>
    return Gen.proj.ProjError.Conversion message

def Gen.proj.from_create {α : Type} [Num α] (error : Gen.engine.CreateError) : Gen.proj.ProjCreateError :=
  Gen.proj.ProjCreateError.ProjError ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")

def Gen.proj.ProjCreateError.code {α : Type} [Num α] (self : Gen.proj.ProjCreateError) : Int :=
  (let t'1 := self; match t'1 with | Gen.proj.ProjCreateError.ArgumentNulError _ => (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) | Gen.proj.ProjCreateError.ProjError message => (if ((Rs.endsWith message (Rs.pStr (Gen.projections.gridshift.GRID_NOT_FOUND (α := α) : String))) = true) then (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) else (match t'1 with | _ => (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int))) | _ => (match t'1 with | _ => (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int)))

def Gen.proj.ProjError.from_TransformError {α : Type} [Num α] (error : Gen.engine.TransformError) : Gen.proj.ProjError :=
  Gen.proj.ProjError.Conversion ((Gen.engine.TransformError.fmt (α := α) error "").toOption.getD "")

end ProjModel
