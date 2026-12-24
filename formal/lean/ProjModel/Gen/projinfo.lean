-- Written by formal/extract from src/projinfo.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.factory
import ProjModel.Gen.iso19111.pipeline
import ProjModel.Gen.iso19111.wkt

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projinfo

inductive Dialect where
  | Proj
  | Wkt2_2015
  | Wkt2_2019
  | Wkt1Gdal
  | Wkt1Esri
  | ProjJson
  | Sql
deriving Inhabited, Repr, DecidableEq
def Dialect.toIdx : Dialect → Int
  | .Proj => 0
  | .Wkt2_2015 => 1
  | .Wkt2_2019 => 2
  | .Wkt1Gdal => 3
  | .Wkt1Esri => 4
  | .ProjJson => 5
  | .Sql => 6

inductive Failure where
  | Usage (f0 : String)
  | Plain (f0 : String)
deriving Inhabited, Repr, DecidableEq

def INPUT {α : Type} [Num α] : String :=
  "input string"

inductive LogLevel where
  | Info
  | Warn
  | Err
deriving Inhabited, Repr, DecidableEq
def LogLevel.toIdx : LogLevel → Int
  | .Info => 0
  | .Warn => 1
  | .Err => 2

def OTHER_NAME_TYPES {α : Type} [Num α] : (Array Gen.iso19111.factory.ObjectType) :=
  #[Gen.iso19111.factory.ObjectType.Ellipsoid, Gen.iso19111.factory.ObjectType.Datum, Gen.iso19111.factory.ObjectType.DatumEnsemble, Gen.iso19111.factory.ObjectType.CoordinateOperation]

inductive ObjectKind where
  | Crs
  | Operation
  | Ellipsoid
  | Datum
  | Ensemble
deriving Inhabited, Repr, DecidableEq
def ObjectKind.toIdx : ObjectKind → Int
  | .Crs => 0
  | .Operation => 1
  | .Ellipsoid => 2
  | .Datum => 3
  | .Ensemble => 4

inductive SpatialTest where
  | Contains
  | Intersects
deriving Inhabited, Repr, DecidableEq
def SpatialTest.toIdx : SpatialTest → Int
  | .Contains => 0
  | .Intersects => 1

structure Options (α : Type) where
  help : Bool
  version : Bool
  quiet : Bool
  single_line : Bool
  summary : Bool
  searchpaths : Bool
  remote_data : Bool
  dump_db_structure : Bool
  format_given : Bool
  dialects : (Array Gen.projinfo.Dialect)
  code : (Option String)
  source : (Option String)
  target : (Option String)
  positional : Int
  kind : (Option Gen.projinfo.ObjectKind)
  list_crs : (Option String)
  authorities : (Array String)
  area : (Option String)
  bbox : (Option String)
  spatial_test : (Option Gen.projinfo.SpatialTest)
  crs_extent_use : (Option Gen.iso19111.factory.CrsExtentUse)
  grid_check : (Option Gen.iso19111.factory.GridAvailabilityUse)
  accuracy : (Option α)
  source_epoch : (Option α)
  target_epoch : (Option α)
  hide_ballpark : Bool
  alternative_grid_names : Gen.iso19111.factory.AlternativeGridNames
  promote_3d : Bool
  normalize_axis_order : Bool
  output_id : (Option (String × String))
  all : Bool
deriving Inhabited

def RELEASE {α : Type} [Num α] : String :=
  "Rel. 9.9.1, December 15th, 2026"

inductive Status where
  | Success
  | Failure
deriving Inhabited, Repr, DecidableEq
def Status.toIdx : Status → Int
  | .Success => 0
  | .Failure => 1

structure Report where
  output : String
  warnings : (Array String)
  warning_bytes : (Array (Array Int))
  errors : (Array String)
  status : Gen.projinfo.Status
deriving Inhabited, Repr, DecidableEq

def STACK_SIZE {α : Type} [Num α] : Int :=
  ((64 : Int) * (1024 : Int)) * (1024 : Int)

inductive Scope (α : Type) where
  | Anywhere
  | Extent (f0 : (Option (Gen.iso19111.model.BoundingBox α)))
  | AreaName (f0 : String)
deriving Inhabited

inductive Side where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def Side.toIdx : Side → Int
  | .Source => 0
  | .Target => 1

inductive Ties where
  | Name
  | Dimension
deriving Inhabited, Repr, DecidableEq
def Ties.toIdx : Ties → Int
  | .Name => 0
  | .Dimension => 1

structure Warnings where
  f0 : (Array (Array Int))
deriving Inhabited, Repr, DecidableEq

def crs_box {α : Type} [Num α] (info : (Gen.iso19111.factory.CrsInfo α)) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← info.west_lon
  let t'2 ← info.south_lat
  let t'3 ← info.east_lon
  let t'4 ← info.north_lat
  some ((Gen.iso19111.model.BoundingBox.new (α := α)) t'1 t'2 t'3 t'4)

def dialect_header {α : Type} [Num α] (dialect : Gen.projinfo.Dialect) : String :=
  (match dialect with | Gen.projinfo.Dialect.Proj => "PROJ string:" | Gen.projinfo.Dialect.Wkt2_2015 => "WKT2:2015 string:" | Gen.projinfo.Dialect.Wkt2_2019 => "WKT2:2019 string:" | Gen.projinfo.Dialect.Wkt1Gdal => "WKT1:GDAL string:" | Gen.projinfo.Dialect.Wkt1Esri => "WKT1:ESRI string:" | Gen.projinfo.Dialect.ProjJson => "PROJJSON:" | Gen.projinfo.Dialect.Sql => "SQL:")

def export_label {α : Type} [Num α] (dialect : Gen.projinfo.Dialect) : String :=
  (match dialect with | Gen.projinfo.Dialect.Proj => "PROJ string" | Gen.projinfo.Dialect.ProjJson => "PROJJSON" | Gen.projinfo.Dialect.Sql => "SQL" | Gen.projinfo.Dialect.Wkt2_2015 => "WKT2:2015" | Gen.projinfo.Dialect.Wkt2_2019 => "WKT2:2019" | Gen.projinfo.Dialect.Wkt1Gdal => "WKT1:GDAL" | Gen.projinfo.Dialect.Wkt1Esri => "WKT1:ESRI")

def proj_lines {α : Type} [Num α] (options : (Gen.projinfo.Options α)) : Gen.iso19111.pipeline.ProjLines :=
  if options.single_line = true then Gen.iso19111.pipeline.ProjLines.Single else Gen.iso19111.pipeline.ProjLines.Multi

def unreadable {α : Type} [Num α] (label : String) (text : String) (reason : String) : String :=
  "{label}: parsing of '{text}' failed: {reason}"

def usage {α : Type} [Num α] : String :=
  "usage: projinfo [-o formats] [-q] [--version] EPSG:code\n-o: PROJ, WKT2:2019, PROJJSON, or default (PROJ and WKT2:2019).\nOther dialects (WKT1, WKT2:2015, SQL, all) are an error."

def wkt_lines {α : Type} [Num α] (options : (Gen.projinfo.Options α)) : Gen.iso19111.wkt.WktLines :=
  if options.single_line = true then Gen.iso19111.wkt.WktLines.Single else Gen.iso19111.wkt.WktLines.Multi

end Gen.projinfo

end ProjModel
