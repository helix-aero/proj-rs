-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.errno
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj.ProjCreateError where
  | ArgumentNulError (f0 : Gen.outside.NulError)
  | ProjError (f0 : String)
  | MetadataObjectCreation
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.proj.area_of_interest {α : Type} [Num α] (area : (Option (Gen.proj.Area α))) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← area
  let area'2 := t'1
  ((Gen.iso19111.model.BoundingBox.create (α := α)) area'2.west area'2.south area'2.east area'2.north).toOption

@[nospecialize] def Gen.proj.reject_nul {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError Unit) := do
  if ((Rs.bytes text).contains (0 : Int)) = true then
    match (Gen.outside.CString.new (α := α)) text with
    | .error error =>
      throw (Gen.proj.ProjCreateError.ArgumentNulError error)
    | _ =>
      pure ()
  return ()

@[nospecialize] def Gen.proj.ProjCreateError.fmt {α : Type} [Num α] (self : Gen.proj.ProjCreateError) (formatter : String) : (Except Unit String) := do
  let mut formatter := formatter
  match self with
  | Gen.proj.ProjCreateError.ArgumentNulError error =>
    let t'2 := formatter
    formatter := formatter ++ ("A nul byte was found in the PROJ string definition or CRS argument: " ++ ((Gen.outside.NulError.fmt (α := α) error "").toOption.getD ""))
    .ok ()
    return formatter
  | Gen.proj.ProjCreateError.ProjError message =>
    let t'4 := formatter
    formatter := formatter ++ ("The underlying PROJ call failed: " ++ message)
    .ok ()
    return formatter
  | Gen.proj.ProjCreateError.MetadataObjectCreation =>
    let t'6 := formatter
    formatter := formatter ++ "Pipeline objects cannot be used to produce a MetadataObject. Try assigning the epoch to one of the input projections"
    .ok ()
    return formatter

inductive Gen.proj.ProjError where
  | Projection (f0 : String)
  | Conversion (f0 : String)
  | Creation (f0 : Gen.outside.NulError)
  | UnknownAreaOfUse
  | Path
  | Utf8Error (f0 : Gen.outside.Utf8Error)
  | FloatConversion
  | Network
  | RemoteCallbacks
  | RequestCloneError
  | ContentLength
  | HeaderError (f0 : String)
  | DownloadError (f0 : String) (f1 : String) (f2 : Int)
  | Definition
  | NotATransform
  | InvalidCoordinate
  | ExportToJson
  | ExportToWkt
  | GridsNeeded (f0 : String)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.proj.Proj.facade_error {α : Type} [Num α] (error : Gen.engine.TransformError) (report : Gen.proj.Report) : Gen.proj.ProjError := Id.run do
  if error = Gen.engine.TransformError.NetworkUnavailable then
    return Gen.proj.ProjError.Network
  let message := match error with | Gen.engine.TransformError.InvalidCoord => "Invalid coordinate" | other => (Gen.engine.TransformError.fmt (α := α) other "").toOption.getD ""
  match report with
  | Gen.proj.Report.Projection =>
    return Gen.proj.ProjError.Projection message
  | Gen.proj.Report.Conversion =>
    return Gen.proj.ProjError.Conversion message

@[nospecialize] def Gen.proj.from_create {α : Type} [Num α] (error : Gen.engine.CreateError) : Gen.proj.ProjCreateError :=
  Gen.proj.ProjCreateError.ProjError ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")

@[nospecialize] def Gen.proj.ProjError.fmt {α : Type} [Num α] (self : Gen.proj.ProjError) (formatter : String) : (Except Unit String) := do
  let mut formatter := formatter
  match self with
  | Gen.proj.ProjError.Projection message =>
    let t'2 := formatter
    formatter := formatter ++ ("The projection failed with the following error: " ++ message)
    .ok ()
    return formatter
  | Gen.proj.ProjError.Conversion message =>
    let t'4 := formatter
    formatter := formatter ++ ("The conversion failed with the following error: " ++ message)
    .ok ()
    return formatter
  | Gen.proj.ProjError.Creation _ =>
    let t'6 := formatter
    formatter := formatter ++ "Couldn't create a raw pointer from the string"
    .ok ()
    return formatter
  | Gen.proj.ProjError.UnknownAreaOfUse =>
    let t'8 := formatter
    formatter := formatter ++ "The projection area of use is unknown"
    .ok ()
    return formatter
  | Gen.proj.ProjError.Path =>
    let t'10 := formatter
    formatter := formatter ++ "Couldn't convert path to slice"
    .ok ()
    return formatter
  | Gen.proj.ProjError.Utf8Error _ =>
    let t'12 := formatter
    formatter := formatter ++ "Couldn't convert bytes from PROJ to UTF-8"
    .ok ()
    return formatter
  | Gen.proj.ProjError.FloatConversion =>
    let t'14 := formatter
    formatter := formatter ++ "Couldn't convert number to f64"
    .ok ()
    return formatter
  | Gen.proj.ProjError.Network =>
    let t'16 := formatter
    formatter := formatter ++ "A grid is not on disk and could not be downloaded when the point was transformed"
    .ok ()
    return formatter
  | Gen.proj.ProjError.RemoteCallbacks =>
    let t'18 := formatter
    formatter := formatter ++ "Could not set remote grid download callbacks"
    .ok ()
    return formatter
  | Gen.proj.ProjError.RequestCloneError =>
    let t'20 := formatter
    formatter := formatter ++ "Couldn't clone request"
    .ok ()
    return formatter
  | Gen.proj.ProjError.ContentLength =>
    let t'22 := formatter
    formatter := formatter ++ "Could not retrieve content length"
    .ok ()
    return formatter
  | Gen.proj.ProjError.HeaderError key =>
    let t'24 := formatter
    formatter := formatter ++ ("Couldn't retrieve header for key " ++ key)
    .ok ()
    return formatter
  | Gen.proj.ProjError.DownloadError error url retries =>
    let t'26 := formatter
    formatter := formatter ++ ("A " ++ error ++ " error occurred for url " ++ url ++ " after " ++ (toString retries) ++ " retries")
    .ok ()
    return formatter
  | Gen.proj.ProjError.Definition =>
    let t'28 := formatter
    formatter := formatter ++ "The current definition could not be retrieved"
    .ok ()
    return formatter
  | Gen.proj.ProjError.NotATransform =>
    let t'30 := formatter
    formatter := formatter ++ "CRS is not a transform"
    .ok ()
    return formatter
  | Gen.proj.ProjError.InvalidCoordinate =>
    let t'32 := formatter
    formatter := formatter ++ "Invalid coordinate"
    .ok ()
    return formatter
  | Gen.proj.ProjError.ExportToJson =>
    let t'34 := formatter
    formatter := formatter ++ "The definition could not be represented in the requested JSON format"
    .ok ()
    return formatter
  | Gen.proj.ProjError.ExportToWkt =>
    let t'36 := formatter
    formatter := formatter ++ "The definition could not be represented in the requested WKT format"
    .ok ()
    return formatter
  | Gen.proj.ProjError.GridsNeeded message =>
    let t'38 := formatter
    formatter := formatter ++ ("The grids of the operation could not be read: " ++ message)
    .ok ()
    return formatter

@[nospecialize] def Gen.proj.ProjCreateError.code {α : Type} [Num α] (self : Gen.proj.ProjCreateError) : Int :=
  (let t'1 := self; match t'1 with | Gen.proj.ProjCreateError.ArgumentNulError _ => (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) | Gen.proj.ProjCreateError.ProjError message => (if ((Rs.endsWith message (Rs.pStr (Gen.projections.gridshift.GRID_NOT_FOUND (α := α) : String))) = true) then (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) else (match t'1 with | _ => (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int))) | _ => (match t'1 with | _ => (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int)))

@[nospecialize] def Gen.proj.ProjCreateError.source {α : Type} [Num α] (self : Gen.proj.ProjCreateError) : (Option String) :=
  match self with | Gen.proj.ProjCreateError.ArgumentNulError error => some ((Gen.outside.NulError.fmt (α := α) error "").toOption.getD "") | _ => none

@[nospecialize] def Gen.proj.ProjError.code {α : Type} [Num α] (self : Gen.proj.ProjError) : Int :=
  match self with | Gen.proj.ProjError.Projection _ => (Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN (α := α) : Int) | Gen.proj.ProjError.GridsNeeded _ => (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) | Gen.proj.ProjError.Network | Gen.proj.ProjError.RemoteCallbacks | Gen.proj.ProjError.RequestCloneError | Gen.proj.ProjError.ContentLength | Gen.proj.ProjError.HeaderError _ | Gen.proj.ProjError.DownloadError _ _ _ => (Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR (α := α) : Int) | Gen.proj.ProjError.FloatConversion => (Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD (α := α) : Int) | Gen.proj.ProjError.NotATransform => (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int) | Gen.proj.ProjError.InvalidCoordinate => (Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD (α := α) : Int) | _ => (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int)

@[nospecialize] def Gen.proj.ProjError.from_NulError {α : Type} [Num α] (error : Gen.outside.NulError) : Gen.proj.ProjError :=
  Gen.proj.ProjError.Creation error

@[nospecialize] def Gen.proj.ProjError.from_TransformError {α : Type} [Num α] (error : Gen.engine.TransformError) : Gen.proj.ProjError :=
  Gen.proj.ProjError.Conversion ((Gen.engine.TransformError.fmt (α := α) error "").toOption.getD "")

@[nospecialize] def Gen.proj.ProjError.from_Utf8Error {α : Type} [Num α] (error : Gen.outside.Utf8Error) : Gen.proj.ProjError :=
  Gen.proj.ProjError.Utf8Error error

@[nospecialize] def Gen.proj.ProjError.source {α : Type} [Num α] (self : Gen.proj.ProjError) : (Option String) :=
  match self with | Gen.proj.ProjError.Creation error => some ((Gen.outside.NulError.fmt (α := α) error "").toOption.getD "") | Gen.proj.ProjError.Utf8Error error => some ((Gen.outside.Utf8Error.fmt (α := α) error "").toOption.getD "") | _ => none

@[nospecialize] def Gen.proj.f32_from_f64 {α : Type} [Num α] (value : α) : (Except Gen.proj.ProjError α) :=
  .ok ((Gen.proj.narrow_f32 (α := α)) value)

@[nospecialize] def Gen.proj.f32_into_f64 {α : Type} [Num α] (this : α) : (Except Gen.proj.ProjError α) :=
  .ok this

@[nospecialize] def Gen.proj.f64_from_f64 {α : Type} [Num α] (value : α) : (Except Gen.proj.ProjError α) :=
  .ok value

@[nospecialize] def Gen.proj.f64_into_f64 {α : Type} [Num α] (this : α) : (Except Gen.proj.ProjError α) :=
  .ok this

end ProjModel
