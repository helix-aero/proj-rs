-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World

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

structure Gen.proj.Area (α : Type) where
  north : α
  south : α
  east : α
  west : α
deriving Inhabited

@[nospecialize] def Gen.proj.Area.new {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Gen.proj.Area α) :=
  ({ west := west, south := south, east := east, north := north } : (Gen.proj.Area α))

inductive Gen.proj.Report where
  | Projection
  | Conversion
deriving Inhabited, Repr, DecidableEq
def Gen.proj.Report.toIdx : Gen.proj.Report → Int
  | .Projection => 0
  | .Conversion => 1

@[nospecialize] def Gen.proj.is_epsg {α : Type} [Num α] (definition : String) : Bool :=
  (Option.map (fun ((authority, code) : (String × String)) => (Rs.eqIgnoreCase authority "EPSG") && ((Rs.chars code).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch)))) (Rs.splitOnce (Rs.trim definition) (Rs.pChar ':'))).getD false

structure Gen.proj.Info where
  major : Int
  minor : Int
  patch : Int
  release : String
  version : String
  searchpath : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.proj.port_info {α : Type} [Num α] (searchpath : String) : Gen.proj.Info :=
  ({ major := (9 : Int), minor := (9 : Int), patch := (1 : Int), release := "9.9.1", version := "9.9.1", searchpath := searchpath } : Gen.proj.Info)

@[nospecialize] def Gen.proj.FILL_CHUNK {α : Type} [Num α] : Int :=
  (1024 : Int)

@[nospecialize] def Gen.proj.SMALL_BATCH {α : Type} [Num α] : Int :=
  (8 : Int)

inductive Gen.proj.TtlSetting where
  | Respect
  | Ignore
deriving Inhabited, Repr, DecidableEq
def Gen.proj.TtlSetting.toIdx : Gen.proj.TtlSetting → Int
  | .Respect => 0
  | .Ignore => 1

@[nospecialize] def Gen.proj.Area.beq {α : Type} [Num α] (a b : (Gen.proj.Area α)) : Bool :=
  (decide (Num.eq a.north b.north)) && (decide (Num.eq a.south b.south)) && (decide (Num.eq a.east b.east)) && (decide (Num.eq a.west b.west))

@[nospecialize] def Gen.proj.Direction.opposite {α : Type} [Num α] (self : Gen.proj.Direction) : Gen.proj.Direction :=
  match self with | Gen.proj.Direction.Forward => Gen.proj.Direction.Inverse | Gen.proj.Direction.Inverse => Gen.proj.Direction.Forward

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

@[nospecialize] def Gen.proj.option_value {α : Type} [Num α] (item : String) (name : String) : (Option String) :=
  Option.map (fun (_ : String) => Rs.sliceStr item (Rs.slen name) (Rs.slen item)) ((Rs.getStr item 0 (Rs.slen name)).filter (fun (head : String) => Rs.eqIgnoreCase head name))

structure Gen.proj.ProjInfo (α : Type) where
  id' : (Option String)
  description : (Option String)
  definition : (Option String)
  has_inverse : Bool
  accuracy : α
deriving Inhabited

@[nospecialize] def Gen.proj.ProjInfo.beq {α : Type} [Num α] (a b : (Gen.proj.ProjInfo α)) : Bool :=
  (decide (a.id' = b.id')) && (decide (a.description = b.description)) && (decide (a.definition = b.definition)) && (decide (a.has_inverse = b.has_inverse)) && (decide (Num.eq a.accuracy b.accuracy))

@[nospecialize] def Gen.proj.TT_from_xy {α : Type} [Num α] (x : α) (y : α) : (α × α) :=
  (x, y)

@[nospecialize] def Gen.proj.TT_x {α : Type} [Num α] (this : (α × α)) : α :=
  this.1

@[nospecialize] def Gen.proj.TT_y {α : Type} [Num α] (this : (α × α)) : α :=
  this.2

@[nospecialize] def Gen.proj.narrow_f32 {α : Type} [Num α] (value : α) : α :=
  Num.toF32 value

end ProjModel
