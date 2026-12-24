-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.errno
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj.ForceOver where
  | No
  | Yes
deriving Inhabited, Repr, DecidableEq
def Gen.proj.ForceOver.toIdx : Gen.proj.ForceOver → Int
  | .No => 0
  | .Yes => 1

inductive Gen.proj.Direction where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.proj.Direction.toIdx : Gen.proj.Direction → Int
  | .Forward => 0
  | .Inverse => 1

inductive Gen.proj.ProjCreateError where
  | ArgumentNulError (f0 : Gen.outside.NulError)
  | ProjError (f0 : String)
  | MetadataObjectCreation
deriving Inhabited, Repr, DecidableEq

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

structure Gen.proj.Info where
  major : Int
  minor : Int
  patch : Int
  release : String
  version : String
  searchpath : String
deriving Inhabited, Repr, DecidableEq

def Gen.proj.port_info {α : Type} [Num α] (searchpath : String) : Gen.proj.Info :=
  ({ major := (9 : Int), minor := (9 : Int), patch := (1 : Int), release := "9.9.1", version := "9.9.1", searchpath := searchpath } : Gen.proj.Info)

inductive Gen.proj.TtlSetting where
  | Respect
  | Ignore
deriving Inhabited, Repr, DecidableEq
def Gen.proj.TtlSetting.toIdx : Gen.proj.TtlSetting → Int
  | .Respect => 0
  | .Ignore => 1

structure Gen.proj.Area (α : Type) where
  north : α
  south : α
  east : α
  west : α
deriving Inhabited

def Gen.proj.Area.beq {α : Type} [Num α] (a b : (Gen.proj.Area α)) : Bool :=
  (decide (Num.eq a.north b.north)) && (decide (Num.eq a.south b.south)) && (decide (Num.eq a.east b.east)) && (decide (Num.eq a.west b.west))

def Gen.proj.Area.new {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Gen.proj.Area α) :=
  ({ west := west, south := south, east := east, north := north } : (Gen.proj.Area α))

def Gen.proj.Direction.opposite {α : Type} [Num α] (self : Gen.proj.Direction) : Gen.proj.Direction :=
  match self with | Gen.proj.Direction.Forward => Gen.proj.Direction.Inverse | Gen.proj.Direction.Inverse => Gen.proj.Direction.Forward

def Gen.proj.FILL_CHUNK {α : Type} [Num α] : Int :=
  (1024 : Int)

inductive Gen.proj.GridCacheMode where
  | Enabled
  | Disabled
deriving Inhabited, Repr, DecidableEq
def Gen.proj.GridCacheMode.toIdx : Gen.proj.GridCacheMode → Int
  | .Enabled => 0
  | .Disabled => 1

inductive Gen.proj.GridCacheTtl where
  | Never
  | Seconds (f0 : Int)
deriving Inhabited, Repr, DecidableEq

opaque Gen.proj.reject_nul {α : Type} [Num α] (a0 : String) : (Except Gen.proj.ProjCreateError Unit)

inductive Gen.proj.WktOutputAxis where
  | Auto
  | Yes
  | No
deriving Inhabited, Repr, DecidableEq
def Gen.proj.WktOutputAxis.toIdx : Gen.proj.WktOutputAxis → Int
  | .Auto => 0
  | .Yes => 1
  | .No => 2

structure Gen.proj.WktOptions where
  multiline : (Option Bool)
  indentation_width : (Option Int)
  output_axis : (Option Gen.proj.WktOutputAxis)
  strict : (Option Bool)
  allow_ellipsoidal_height_as_vertical_crs : (Option Bool)
  allow_linunit_node : (Option Bool)
deriving Inhabited, Repr, DecidableEq

inductive Gen.proj.WktVersion where
  | Wkt2_2015
  | Wkt2_2015_Simplified
  | Wkt2_2019
  | Wkt2_2019_Simplified
  | Wkt1_Gdal
  | Wkt1_Esri
deriving Inhabited, Repr, DecidableEq
def Gen.proj.WktVersion.toIdx : Gen.proj.WktVersion → Int
  | .Wkt2_2015 => 0
  | .Wkt2_2015_Simplified => 1
  | .Wkt2_2019 => 2
  | .Wkt2_2019_Simplified => 3
  | .Wkt1_Gdal => 4
  | .Wkt1_Esri => 5

inductive Gen.proj.Report where
  | Projection
  | Conversion
deriving Inhabited, Repr, DecidableEq
def Gen.proj.Report.toIdx : Gen.proj.Report → Int
  | .Projection => 0
  | .Conversion => 1

def Gen.proj.option_value {α : Type} [Num α] (item : String) (name : String) : (Option String) :=
  Option.map (fun (_ : String) => Rs.sliceStr item (Rs.slen name) (Rs.slen item)) ((Rs.getStr item 0 (Rs.slen name)).filter (fun (head : String) => Rs.eqIgnoreCase head name))

def Gen.proj.is_epsg {α : Type} [Num α] (definition : String) : Bool :=
  (Option.map (fun ((authority, code) : (String × String)) => (Rs.eqIgnoreCase authority "EPSG") && ((Rs.chars code).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch)))) (Rs.splitOnce (Rs.trim definition) (Rs.pChar ':'))).getD false

structure Gen.proj.ProjInfo (α : Type) where
  id' : (Option String)
  description : (Option String)
  definition : (Option String)
  has_inverse : Bool
  accuracy : α
deriving Inhabited

opaque Gen.proj.ProjCreateError.fmt {α : Type} [Num α] (a0 : Gen.proj.ProjCreateError) (a1 : String) : (Except Unit String)

def Gen.proj.ProjError.code {α : Type} [Num α] (self : Gen.proj.ProjError) : Int :=
  match self with | Gen.proj.ProjError.Projection _ => (Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN (α := α) : Int) | Gen.proj.ProjError.GridsNeeded _ => (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) | Gen.proj.ProjError.Network | Gen.proj.ProjError.RemoteCallbacks | Gen.proj.ProjError.RequestCloneError | Gen.proj.ProjError.ContentLength | Gen.proj.ProjError.HeaderError _ | Gen.proj.ProjError.DownloadError _ _ _ => (Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR (α := α) : Int) | Gen.proj.ProjError.FloatConversion => (Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD (α := α) : Int) | Gen.proj.ProjError.NotATransform => (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int) | Gen.proj.ProjError.InvalidCoordinate => (Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD (α := α) : Int) | _ => (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int)

def Gen.proj.ProjError.fmt {α : Type} [Num α] (self : Gen.proj.ProjError) (formatter : String) : (Except Unit String) := do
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

def Gen.proj.ProjError.from_NulError {α : Type} [Num α] (error : Gen.outside.NulError) : Gen.proj.ProjError :=
  Gen.proj.ProjError.Creation error

def Gen.proj.ProjError.from_Utf8Error {α : Type} [Num α] (error : Gen.outside.Utf8Error) : Gen.proj.ProjError :=
  Gen.proj.ProjError.Utf8Error error

def Gen.proj.ProjInfo.beq {α : Type} [Num α] (a b : (Gen.proj.ProjInfo α)) : Bool :=
  (decide (a.id' = b.id')) && (decide (a.description = b.description)) && (decide (a.definition = b.definition)) && (decide (a.has_inverse = b.has_inverse)) && (decide (Num.eq a.accuracy b.accuracy))

def Gen.proj.SMALL_BATCH {α : Type} [Num α] : Int :=
  (8 : Int)

def Gen.proj.narrow_f32 {α : Type} [Num α] (value : α) : α :=
  Num.toF32 value

end ProjModel
