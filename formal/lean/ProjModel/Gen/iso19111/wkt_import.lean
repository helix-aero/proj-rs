-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.wkt_import

inductive AxisFrame where
  | Geocentric
  | Other
deriving Inhabited, Repr, DecidableEq
def AxisFrame.toIdx : AxisFrame → Int
  | .Geocentric => 0
  | .Other => 1

def BODY_RELATIVE {α : Type} [Num α] : α :=
  (0.007 : α)

def DEGREE_SI {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

def EARTH_RADIUS {α : Type} [Num α] : α :=
  (6375000.0 : α)

inductive EnsembleBody where
  | Ellipsoid
  | Vertical
deriving Inhabited, Repr, DecidableEq
def EnsembleBody.toIdx : EnsembleBody → Int
  | .Ellipsoid => 0
  | .Vertical => 1

inductive IdConflict where
  | Unset
  | Keep
deriving Inhabited, Repr, DecidableEq
def IdConflict.toIdx : IdConflict → Int
  | .Unset => 0
  | .Keep => 1

inductive NameInNode where
  | Present
  | Absent
deriving Inhabited, Repr, DecidableEq
def NameInNode.toIdx : NameInNode → Int
  | .Present => 0
  | .Absent => 1

inductive ParameterSyntax where
  | Wkt
  | Abridged
deriving Inhabited, Repr, DecidableEq
def ParameterSyntax.toIdx : ParameterSyntax → Int
  | .Wkt => 0
  | .Abridged => 1

inductive PolarVariant where
  | A
  | B
deriving Inhabited, Repr, DecidableEq
def PolarVariant.toIdx : PolarVariant → Int
  | .A => 0
  | .B => 1

structure Props (α : Type) where
  name : String
  identifiers : (Array Gen.iso19111.model.Identifier)
  remarks : String
  deprecated : Bool
  domains : (Array (Gen.iso19111.model.ObjectDomain α))
  version : (Option String)
  extension_proj4 : String
deriving Inhabited

def REL_UNIT {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def US_FOOT {α : Type} [Num α] : α :=
  (12.0 : α) / (39.37 : α)

inductive WktDialect where
  | Wkt1Gdal
  | Wkt1Esri
  | Wkt2_2015
  | Wkt2_2019
  | NotWkt
deriving Inhabited, Repr, DecidableEq
def WktDialect.toIdx : WktDialect → Int
  | .Wkt1Gdal => 0
  | .Wkt1Esri => 1
  | .Wkt2_2015 => 2
  | .Wkt2_2019 => 3
  | .NotWkt => 4

structure WktNode where
  value : String
  children : (Array Gen.iso19111.wkt_import.WktNode)
deriving Inhabited

def ci_eq {α : Type} [Num α] (left : String) (right : String) : Bool :=
  Rs.eqIgnoreCase left right

def WktNode.child {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) (names : (Array String)) : (Option Gen.iso19111.wkt_import.WktNode) :=
  self.children.find? (fun (child : Gen.iso19111.wkt_import.WktNode) => names.any (fun (name : String) => (Gen.iso19111.wkt_import.ci_eq (α := α)) child.value name))

def WktNode.children' {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) : (Array Gen.iso19111.wkt_import.WktNode) :=
  self.children

def WktNode.children_named {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) (name : String) : (Array Gen.iso19111.wkt_import.WktNode) :=
  self.children.filter (fun (child : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.ci_eq (α := α)) child.value name)

def WktNode.count_named {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) (name : String) : Int :=
  Int.ofNat (self.children.filter (fun (child : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.ci_eq (α := α)) child.value name)).size

def invalid {α : Type} [Num α] (message : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Invalid message

def skip_space {α : Type} [Num α] (text : String) (index : Int) : Int := Id.run do
  let mut index := index
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (ch : Char) => Rs.isAsciiWs (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0)).getD false) = true) then break
    index := index + (1 : Int)
  return index

partial def parse_node {α : Type} [Num α] (text : String) (index_start : Int) (level : Int) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktNode × Int)) := do
  if level = (16 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "too many nesting levels")
  let mut index := (Gen.iso19111.wkt_import.skip_space (α := α)) text index_start
  if index = (Rs.slen text) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "whitespace only string")
  let mut value : String := ""
  let mut in_string := false
  let mut printed := false
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Rs.slen text)) then break
    let rest := Rs.sliceStr text index (Rs.slen text)
    let ch : Char := (Rs.getO (Rs.chars rest) 0).getD default
    if (¬ (in_string = true)) ∧ (((match ch with | '[' | '(' | ',' | ']' | ')' => true | _ => false) = true) ∨ ((Rs.isAsciiWs (Rs.cp ch)) = true)) then
      break
    if ch = '"' then
      if ¬ (in_string = true) then
        in_string := true
        printed := false
        value := value.push '"'
        index := index + (1 : Int)
      else
        if ¬ (printed = true) then
          if (Rs.startsWith (Rs.sliceStr rest (1 : Int) (Rs.slen rest)) (Rs.pChar '"')) = true then
            value := value.push '"'
            index := index + (2 : Int)
          else
            in_string := false
            value := value.push '"'
            index := index + (1 : Int)
        else
          value := value.push '"'
          index := index + (1 : Int)
    else
      if (¬ (in_string = true)) ∧ ((Rs.startsWith rest (Rs.pChar '“')) = true) then
        in_string := true
        printed := true
        value := value.push '"'
        index := index + (Int.ofNat '“'.utf8Size)
      else
        if ((in_string = true) ∧ (printed = true)) ∧ ((Rs.startsWith rest (Rs.pChar '”')) = true) then
          in_string := false
          printed := false
          value := value.push '"'
          index := index + (Int.ofNat '”'.utf8Size)
        else
          value := value.push ch
          index := index + (Int.ofNat ch.utf8Size)
  index := (Gen.iso19111.wkt_import.skip_space (α := α)) text index
  if index = (Rs.slen text) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) (if index_start = (0 : Int) then "missing [" else "missing , or ]"))
  let mut node := ({ value := value, children := #[] } : Gen.iso19111.wkt_import.WktNode)
  let ch : Char := (Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0).getD default
  if index_start > (0 : Int) then
    if (ch = ',') then
      return (node, index + (1 : Int))
    if ((ch = ']') ∨ (ch = ')')) then
      return (node, index)
  if (ch ≠ '[') ∧ (ch ≠ '(') then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing [")
  index := index + (1 : Int)
  index := (Gen.iso19111.wkt_import.skip_space (α := α)) text index
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Rs.slen text)) then break
    let closer : Char := (Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0).getD default
    if ((closer = ']') ∨ (closer = ')')) then
      break
    let t'1 ← (Gen.iso19111.wkt_import.parse_node (α := α)) text index (level + (1 : Int))
    let (child, next) := t'1
    if next ≤ index then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ]")
    index := (Gen.iso19111.wkt_import.skip_space (α := α)) text next
    node := ({ node with children := node.children.push child } : Gen.iso19111.wkt_import.WktNode)
    if (index < (Rs.slen text)) ∧ ((Rs.startsWith (Rs.sliceStr text index (Rs.slen text)) (Rs.pChar ',')) = true) then
      index := index + (1 : Int)
      index := (Gen.iso19111.wkt_import.skip_space (α := α)) text index
  if ((index = (Rs.slen text)) ∨ (¬ ((match Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0 with | .some ']' | .some ')' => true | _ => false) = true))) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ]")
  return (node, index + (1 : Int))

def WktNode.create_from {α : Type} [Num α] (wkt : String) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.wkt_import.WktNode) := do
  let t'1 ← (Gen.iso19111.wkt_import.parse_node (α := α)) wkt (0 : Int) (0 : Int)
  let (node, _) := t'1
  return node

def escape_quoted {α : Type} [Num α] (value : String) : String := Id.run do
  if (((Rs.slen value) > (2 : Int)) ∧ ((Rs.startsWith value (Rs.pChar '"')) = true)) ∧ ((Rs.endsWith value (Rs.pChar '"')) = true) then
    let mut out := "\""
    out := out ++ (Rs.replace (Rs.sliceStr value (1 : Int) ((Rs.slen value) - (1 : Int))) (Rs.pChar '"') "\"\"")
    out := out.push '"'
    return out
  else
    return value

partial def WktNode.to_wkt {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) : String := Id.run do
  let mut out := (Gen.iso19111.wkt_import.escape_quoted (α := α)) self.value
  if ¬ (self.children.isEmpty = true) then
    out := out.push '['
    for (index, child) in self.children.mapIdx fun k x => ((k : Int), x) do
      if index > (0 : Int) then
        out := (out.push ',')
      out := out ++ (Gen.iso19111.wkt_import.WktNode.to_wkt (α := α) child)
    out := out.push ']'
  return out

def WktNode.value' {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) : String :=
  self.value

def as_f64 {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError α) := do
  let text := Rs.trim node.value
  if (text.isEmpty = true) ∨ ((Rs.startsWith text (Rs.pChar '"')) = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not a number: " ++ text))
  Except.mapError (fun (_ : Unit) => (Gen.iso19111.wkt_import.invalid (α := α)) ("not a number: " ++ text)) (Rs.parseF text : Except Unit α)

def axes_are {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) (first : String) (second : String) : Bool :=
  (let axes := Gen.iso19111.wkt_import.WktNode.children_named (α := α) node "AXIS"; let direction := fun (index : Int) => Option.map (fun (token : Gen.iso19111.wkt_import.WktNode) => token.value) ((Rs.getO axes index).bind (fun (axis : Gen.iso19111.wkt_import.WktNode) => Rs.getO axis.children (1 : Int))); (decide ((Int.ofNat axes.size) = (2 : Int))) && (match (direction (0 : Int), direction (1 : Int)) with | (.some one, .some two) => (((Gen.iso19111.wkt_import.ci_eq (α := α)) one first) && ((Gen.iso19111.wkt_import.ci_eq (α := α)) two second)) | _ => false))

def canonical_direction {α : Type} [Num α] (token : String) : (Option String) := Id.run do
  let NAMES : (Array String) := #["north", "northNorthEast", "northEast", "eastNorthEast", "east", "eastSouthEast",
    "southEast", "southSouthEast", "south", "southSouthWest", "southWest", "westSouthWest",
    "west", "westNorthWest", "northWest", "northNorthWest", "up", "down",
    "geocentricX", "geocentricY", "geocentricZ", "columnPositive", "columnNegative", "rowPositive",
    "rowNegative", "displayRight", "displayLeft", "displayUp", "displayDown", "forward",
    "aft", "port", "starboard", "clockwise", "counterClockwise", "towards",
    "awayFrom", "future", "past", "unspecified"]
  match NAMES.find? (fun (name : String) => Rs.eqIgnoreCase name token) with
  | .some found =>
    return some found
  | _ =>
    pure ()
  match Rs.upper token with
  | "NORTH" =>
    return some "north"
  | "SOUTH" =>
    return some "south"
  | "EAST" =>
    return some "east"
  | "WEST" =>
    return some "west"
  | "UP" =>
    return some "up"
  | "DOWN" =>
    return some "down"
  | _ =>
    return none

def ci_contains {α : Type} [Num α] (text : String) (needle : String) : Bool :=
  Rs.contains (Rs.lower text) (Rs.pStr (Rs.lower needle))

def dms_prime_meridian {α : Type} [Num α] (name : String) : (Option (Int × α × α)) :=
  (let TABLE : (Array (String × Int × α × α)) := #[("Lisbon", (-9 : Int), (7.0 : α), (54.862 : α)), ("Bogota", (-74 : Int), (4.0 : α), (51.3 : α)), ("Madrid", (-3 : Int), (41.0 : α), (14.55 : α)), ("Rome", (12 : Int), (27.0 : α), (8.4 : α)), ("Bern", (7 : Int), (26.0 : α), (22.5 : α)), ("Jakarta", (106 : Int), (48.0 : α), (27.79 : α)),
    ("Ferro", (-17 : Int), (40.0 : α), (0.0 : α)), ("Brussels", (4 : Int), (22.0 : α), (4.71 : α)), ("Stockholm", (18 : Int), (3.0 : α), (29.8 : α)), ("Athens", (23 : Int), (42.0 : α), (58.815 : α)), ("Oslo", (10 : Int), (43.0 : α), (22.5 : α)), ("Paris RGS", (2 : Int), (20.0 : α), (13.95 : α)),
    ("Paris_RGS", (2 : Int), (20.0 : α), (13.95 : α))]; Option.map (fun ((_, degrees, minutes, seconds) : (String × Int × α × α)) => (degrees, minutes, seconds)) (TABLE.find? (fun ((entry, _, _, _) : (String × Int × α × α)) => decide (entry = name))))

def gdal_hardcoded_geoid {α : Type} [Num α] (name : String) : Bool :=
  (decide (name = "g2003conus.gtx,g2003alaska.gtx,g2003h01.gtx,g2003p01.gtx")) || (decide (name = "g2012a_conus.gtx,g2012a_alaska.gtx,g2012a_guam.gtx,g2012a_hawaii.gtx,g2012a_puertorico.gtx,g2012a_samoa.gtx"))

def guess_parameter_unit {α : Type} [Num α] (name : String) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) : (Option (Gen.iso19111.model.UnitOfMeasure α)) := Id.run do
  if (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "scale") = true) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "scaling factor") = true) then
    return some ({ name := "unity", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))
  if (((((((((Gen.iso19111.wkt_import.ci_contains (α := α)) name "latitude") = true) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "longitude") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "meridian") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "parallel") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "azimuth") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "angle") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "heading") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "rotation") = true) then
    return some angular
  if ((((Gen.iso19111.wkt_import.ci_contains (α := α)) name "easting") = true) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "northing") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "height") = true) then
    return some linear
  return none

def strip_quotes {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : String :=
  (let value := node.value; if (((Rs.slen value) ≥ (2 : Int)) ∧ ((Rs.startsWith value (Rs.pChar '"')) = true)) ∧ ((Rs.endsWith value (Rs.pChar '"')) = true) then (Rs.sliceStr value (1 : Int) ((Rs.slen value) - (1 : Int))) else value)

def has_center_latitude {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : Bool :=
  node.children.any (fun (child : Gen.iso19111.wkt_import.WktNode) => ((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "PARAMETER") && ((Option.map (fun (name : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) name) "center_latitude") (Rs.getO child.children 0)).getD false))

def has_web_merc_proj4 {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) (projection : Gen.iso19111.wkt_import.WktNode) : Bool := Id.run do
  let .some name := Rs.getO projection.children 0
    | return false
  if ¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) (Rs.replace ((Gen.iso19111.wkt_import.strip_quotes (α := α)) name) (Rs.pAny #['_', ' ', '-']) "") "Mercator1SP") = true) then
    return false
  let .some extension := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EXTENSION"]
    | return false
  let t'1 := extension.children
    | return false
  let key := Rs.idx t'1 0
  let value := Rs.idx t'1 1
  if ¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) key) "PROJ4") = true) then
    return false
  let text := (Gen.iso19111.wkt_import.strip_quotes (α := α)) value
  let absent_or := fun (key : String) (expected : String) => (!(Rs.contains text (Rs.pStr key))) || (Rs.contains text (Rs.pStr expected))
  return (((#["+proj=merc", "+a=6378137", "+b=6378137", "+lon_0=0", "+x_0=0", "+y_0=0", "+nadgrids=@null"].all (fun (needle : String) => Rs.contains text (Rs.pStr needle))) && (absent_or "+lat_ts=" "+lat_ts=0")) && (absent_or "+k=" "+k=1")) && (absent_or "+units=" "+units=m")

def parameter {α : Type} [Num α] (name : String) (code : String) (value : α) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Parameter α) :=
  ({ name := name, code_space := "EPSG", code := code, value := Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Parameter α))

def helmert_parameters {α : Type} [Num α] (values : (Array α)) : (Array (Gen.iso19111.model.Parameter α)) :=
  (let names := #[("X-axis translation", "8605", Gen.iso19111.model.UnitKind.Linear), ("Y-axis translation", "8606", Gen.iso19111.model.UnitKind.Linear), ("Z-axis translation", "8607", Gen.iso19111.model.UnitKind.Linear), ("X-axis rotation", "8608", Gen.iso19111.model.UnitKind.Angular), ("Y-axis rotation", "8609", Gen.iso19111.model.UnitKind.Angular), ("Z-axis rotation", "8610", Gen.iso19111.model.UnitKind.Angular), ("Scale difference", "8611", Gen.iso19111.model.UnitKind.Scale)]; (values.zip names).map (fun ((value, (name, code, kind)) : (α × (String × String × Gen.iso19111.model.UnitKind))) => (let unit := match kind with | Gen.iso19111.model.UnitKind.Linear => Gen.iso19111.model.UnitOfMeasure.metre (α := α) | Gen.iso19111.model.UnitKind.Angular => ({ name := "arc-second", factor := (Gen.iso19111.wkt_import.DEGREE_SI (α := α) : α) / (3600.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "EPSG", code := "9104" } : (Gen.iso19111.model.UnitOfMeasure α)) | _ => ({ name := "parts per million", factor := (1.0e-6 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "EPSG", code := "9202" } : (Gen.iso19111.model.UnitOfMeasure α)); (Gen.iso19111.wkt_import.parameter (α := α)) name code value unit)))

def interpolation_code {α : Type} [Num α] (number : α) : (Option Int) := Id.run do
  if (¬ ((Num.isFinite number) = true)) ∨ (¬ Num.eq (number - Num.trunc number) (0.0 : α)) then
    return none
  return (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) "{number:.0}").toOption

def matches_any {α : Type} [Num α] (name : String) (keywords : (Array String)) : Bool :=
  keywords.any (fun (keyword : String) => (Gen.iso19111.wkt_import.ci_eq (α := α)) name keyword)

def is_geodetic_keyword {α : Type} [Num α] (name : String) : Bool :=
  (Gen.iso19111.wkt_import.matches_any (α := α)) name #["GEODCRS", "GEODETICCRS", "GEOGCRS", "GEOGRAPHICCRS", "GEOGCS", "GEOCCS", "BASEGEODCRS", "BASEGEOGCRS"]

def is_crs_keyword {α : Type} [Num α] (name : String) : Bool :=
  ((Gen.iso19111.wkt_import.is_geodetic_keyword (α := α)) name) || ((Gen.iso19111.wkt_import.matches_any (α := α)) name #["PROJCS", "PROJCRS", "PROJECTEDCRS", "VERTCRS", "VERTICALCRS", "VERT_CS",
    "VERTCS", "COMPOUNDCRS", "COMPD_CS", "BOUNDCRS", "ENGCRS", "ENGINEERINGCRS",
    "LOCAL_CS", "TIMECRS", "PARAMETRICCRS", "DERIVEDPROJCRS"])

def is_interpolation_code_parameter {α : Type} [Num α] (props : (Gen.iso19111.wkt_import.Props α)) : Bool :=
  ((decide (props.name = "EPSG code for Interpolation CRS")) || (decide (props.name = "EPSG code for Horizontal CRS"))) || ((Option.map (fun (id' : Gen.iso19111.model.Identifier) => (decide (id'.code_space = "EPSG")) && (match id'.code with | "1048" | "1037" => true | _ => false)) (Rs.getO props.identifiers 0)).getD false)

def is_interpolation_parameter {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  (((decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "EPSG code for Interpolation CRS")) || (decide ((Gen.iso19111.model.Parameter.code' (α := α) parameter) = "1048"))) || (decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "EPSG code for Horizontal CRS"))) || (decide ((Gen.iso19111.model.Parameter.code' (α := α) parameter) = "1037"))

def is_one_measure {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (decide (Num.eq measure.value (1.0 : α))) | _ => false

def is_temporal_cs_type {α : Type} [Num α] (cs_type : String) : Bool :=
  (Gen.iso19111.wkt_import.matches_any (α := α)) cs_type #["temporal", "TemporalDateTime", "TemporalCount", "TemporalMeasure"]

def is_web_mercator_node {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) (props : (Gen.iso19111.wkt_import.Props α)) : Bool :=
  (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CONVERSION"]).isNone && ((((Option.map (fun (projection : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.has_web_merc_proj4 (α := α)) node projection) (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PROJECTION"])).getD false) || ((Gen.iso19111.wkt_import.ci_eq (α := α)) props.name "WGS_84_Pseudo_Mercator")) || ((Gen.iso19111.wkt_import.ci_eq (α := α)) props.name "WGS_1984_Web_Mercator"))

def latitude_near_pole {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) : Bool := Id.run do
  let .some parameter := parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "latitude_of_origin")
    | return false
  let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
    | return false
  let degrees := Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  return decide ((Num.abs ((Num.abs degrees) - (90.0 : α))) < (1.0e-10 : α))

def non_zero_measure {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (decide (¬ Num.eq measure.value (0.0 : α))) | _ => false

def normalize_axis {α : Type} [Num α] (name : String) : String := Id.run do
  let mut chars := Rs.chars name
  let t'1 := Rs.getO chars 0
  chars := Rs.slice chars 1 (Int.ofNat chars.size)
  match t'1 with
  | .some first =>
    let mut out : String := ""
    out := out.push (Rs.upperC first)
    out := out ++ (String.ofList chars.toList)
    return out
  | .none =>
    return ""

def optional_number {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) (keyword : String) : (Except Gen.iso19111.model.FactoryError (Option α)) := do
  let .some child := Gen.iso19111.wkt_import.WktNode.child (α := α) node #[keyword]
    | return none
  if (Int.ofNat child.children.size) ≠ (1 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not enough children in " ++ keyword ++ " node"))
  if ((Rs.startsWith (Rs.idx child.children (0 : Int)).value (Rs.pChar '"')) = true) ∨ (((Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx child.children (0 : Int))).toOption.isNone = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildAxis: invalid " ++ keyword ++ " value: " ++ (Rs.idx child.children (0 : Int)).value))
  let t'1 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx child.children (0 : Int))
  return some t'1

def point_motion_epochs {α : Type} [Num α] (name : String) : (Option (α × α)) := do
  let t'1 ← Rs.splitOnce name (Rs.pStr " from epoch ")
  let (_, rest) := t'1
  let t'2 ← Rs.splitOnce rest (Rs.pStr " to epoch ")
  let (source, target) := t'2
  let t'3 ← (Rs.parseF (Rs.trim source) : Except Unit α).toOption
  let t'4 ← (Rs.parseF (Rs.trim target) : Except Unit α).toOption
  some (t'3, t'4)

def polar_stereographic_parameters {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) (variant : Gen.iso19111.wkt_import.PolarVariant) : (Array (Gen.iso19111.model.Parameter α)) :=
  (let read := fun (name : String) => parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => some measure | _ => none); let or_none := fun (measure : (Option (Gen.iso19111.model.Measure α))) => measure.getD ({ value := (0.0 : α), unit := Gen.iso19111.model.UnitOfMeasure.none' (α := α) } : (Gen.iso19111.model.Measure α)); let made := fun (name : String) (code : String) (measure : (Gen.iso19111.model.Measure α)) => ({ name := name, code_space := "EPSG", code := code, value := Gen.iso19111.model.ParameterValue.Measure measure } : (Gen.iso19111.model.Parameter α)); let latitude := or_none (read "latitude_of_origin"); let meridian := or_none (read "central_meridian"); let easting := or_none (read "false_easting"); let northing := or_none (read "false_northing"); match variant with | Gen.iso19111.wkt_import.PolarVariant.B => #[made "Latitude of standard parallel" "8832" latitude, made "Longitude of origin" "8833" meridian, made "False easting" "8806" easting, made "False northing" "8807" northing] | Gen.iso19111.wkt_import.PolarVariant.A => (let scale := (read "scale_factor").getD ({ value := (1.0 : α), unit := Gen.iso19111.model.UnitOfMeasure.unity (α := α) } : (Gen.iso19111.model.Measure α)); #[made "Latitude of natural origin" "8801" latitude, made "Longitude of natural origin" "8802" meridian, made "Scale factor at natural origin" "8805" scale, made "False easting" "8806" easting, made "False northing" "8807" northing]))

def proj4_grids_of {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : (Option String) := do
  let t'1 ← Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EXTENSION"]
  let extension := t'1
  if ((Int.ofNat extension.children.size) = (2 : Int)) ∧ (((Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (0 : Int))) "PROJ4_GRIDS") = true) then
    some ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (1 : Int)))
  else
    none

def remove_inverse_of {α : Type} [Num α] (props : (Gen.iso19111.wkt_import.Props α)) : (Gen.iso19111.wkt_import.Props α) := Id.run do
  let mut props := props
  match Rs.stripPrefix props.name (Rs.pStr "Inverse of ") with
  | .some name =>
    props := ({ props with name := name } : (Gen.iso19111.wkt_import.Props α))
  | _ =>
    pure ()
  for t'2 in Rs.rangeI 0 (Int.ofNat props.identifiers.size) do
    let t'5 := t'2
    match (Rs.stripPrefix (Rs.idx props.identifiers t'5).code_space (Rs.pStr "INVERSE(")).bind (fun (code_space : String) => (Rs.stripSuffix code_space (Rs.pChar ')'))) with
    | .some code_space =>
      props := ({ props with identifiers := Rs.setIdx props.identifiers t'5 ({ (Rs.idx props.identifiers t'5) with code_space := code_space } : Gen.iso19111.model.Identifier) } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  return props

def split_axis {α : Type} [Num α] (designation : String) : (String × String) := Id.run do
  match Rs.rfind designation (Rs.pStr " (") with
  | .some open' =>
    if ((Rs.endsWith designation (Rs.pChar ')')) = true) then
      let name := (Gen.iso19111.wkt_import.normalize_axis (α := α)) (Rs.sliceStr designation 0 open')
      let abbreviation := Rs.sliceStr designation (open' + (2 : Int)) ((Rs.slen designation) - (1 : Int))
      return (name, abbreviation)
  | _ =>
    pure ()
  if (((Rs.startsWith designation (Rs.pChar '(')) = true) ∧ ((Rs.endsWith designation (Rs.pChar ')')) = true)) ∧ ((Rs.slen designation) ≥ (2 : Int)) then
    let abbreviation := Rs.sliceStr designation (1 : Int) ((Rs.slen designation) - (1 : Int))
    let name := match abbreviation with | "E" => "Easting" | "N" => "Northing" | "lat" => "Latitude" | "lon" => "Longitude" | _ => ""
    return (name, abbreviation)
  let name := (Gen.iso19111.wkt_import.normalize_axis (α := α)) designation
  let abbreviation := if name = "Latitude" then "lat" else (if name = "Longitude" then "lon" else (if name = "Ellipsoidal height" then "h" else ""))
  return (name, abbreviation)

def units_close {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (let scale := Num.max (Num.max (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left)) (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) (1.0 : α); decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ ((1.0e-10 : α) * scale)))

def wkt1_method {α : Type} [Num α] (name : String) : (String × String) :=
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Transverse_Mercator") = true then ("Transverse Mercator", "9807") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Transverse_Mercator_South_Orientated") = true then ("Transverse Mercator (South Orientated)", "9808") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Lambert_Conformal_Conic_1SP") = true then ("Lambert Conic Conformal (1SP)", "9801") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Lambert_Conformal_Conic_2SP") = true then ("Lambert Conic Conformal (2SP)", "9802") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Albers_Conic_Equal_Area") = true then ("Albers Equal Area", "9822") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Mercator_1SP") = true then ("Mercator (variant A)", "9804") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Mercator_2SP") = true then ("Mercator (variant B)", "9805") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Polar_Stereographic") = true then ("Polar Stereographic (variant A)", "9810") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Oblique_Stereographic") = true then ("Oblique Stereographic", "9809") else (if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Hotine_Oblique_Mercator") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Hotine_Oblique_Mercator_Azimuth_Natural_Origin") = true) then ("Hotine Oblique Mercator (variant A)", "9812") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Hotine_Oblique_Mercator_Azimuth_Center") = true then ("Hotine Oblique Mercator (variant B)", "9815") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Krovak") = true then ("Krovak", "9819") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Cassini_Soldner") = true then ("Cassini-Soldner", "9806") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Equidistant_Cylindrical") = true then ("Equidistant Cylindrical", "1028") else ("", ""))))))))))))))

def wkt1_parameter {α : Type} [Num α] (name : String) : (Option (String × String × Gen.iso19111.model.UnitKind)) :=
  (let name := Rs.trimMatches name (Rs.pChar '"'); if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "latitude_of_origin") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "latitude_of_center") = true) then (some ("Latitude of natural origin", "8801", Gen.iso19111.model.UnitKind.Angular)) else (if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "central_meridian") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "longitude_of_center") = true) then (some ("Longitude of natural origin", "8802", Gen.iso19111.model.UnitKind.Angular)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "scale_factor") = true then (some ("Scale factor at natural origin", "8805", Gen.iso19111.model.UnitKind.Scale)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "false_easting") = true then (some ("False easting", "8806", Gen.iso19111.model.UnitKind.Linear)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "false_northing") = true then (some ("False northing", "8807", Gen.iso19111.model.UnitKind.Linear)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "standard_parallel_1") = true then (some ("Latitude of 1st standard parallel", "8823", Gen.iso19111.model.UnitKind.Angular)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "standard_parallel_2") = true then (some ("Latitude of 2nd standard parallel", "8824", Gen.iso19111.model.UnitKind.Angular)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "azimuth") = true then (some ("Azimuth of initial line", "8813", Gen.iso19111.model.UnitKind.Angular)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "rectified_grid_angle") = true then (some ("Angle from Rectified to Skew Grid", "8814", Gen.iso19111.model.UnitKind.Angular)) else none)))))))))

end Gen.iso19111.wkt_import

end ProjModel
