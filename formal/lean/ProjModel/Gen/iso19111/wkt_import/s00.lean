-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.wkt_import.WktDialect where
  | Wkt1Gdal
  | Wkt1Esri
  | Wkt2_2015
  | Wkt2_2019
  | NotWkt
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt_import.WktDialect.toIdx : Gen.iso19111.wkt_import.WktDialect → Int
  | .Wkt1Gdal => 0
  | .Wkt1Esri => 1
  | .Wkt2_2015 => 2
  | .Wkt2_2019 => 3
  | .NotWkt => 4

inductive Gen.iso19111.wkt_import.IdConflict where
  | Unset
  | Keep
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt_import.IdConflict.toIdx : Gen.iso19111.wkt_import.IdConflict → Int
  | .Unset => 0
  | .Keep => 1

structure Gen.iso19111.wkt_import.WktNode where
  value : String
  children : (Array Gen.iso19111.wkt_import.WktNode)

instance Gen.iso19111.wkt_import.WktNode.instInhabited : Inhabited Gen.iso19111.wkt_import.WktNode := ⟨⟨default, default⟩⟩

@[nospecialize] def Gen.iso19111.wkt_import.ci_eq {α : Type} [Num α] (left : String) (right : String) : Bool :=
  Rs.eqIgnoreCase left right

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.child {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) (names : (Array String)) : (Option Gen.iso19111.wkt_import.WktNode) :=
  self.children.find? (fun (child : Gen.iso19111.wkt_import.WktNode) => names.any (fun (name : String) => (Gen.iso19111.wkt_import.ci_eq (α := α)) child.value name))

inductive Gen.iso19111.wkt_import.EnsembleBody where
  | Ellipsoid
  | Vertical
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt_import.EnsembleBody.toIdx : Gen.iso19111.wkt_import.EnsembleBody → Int
  | .Ellipsoid => 0
  | .Vertical => 1

@[nospecialize] def Gen.iso19111.wkt_import.strip_quotes {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : String :=
  (let value := node.value; if (((Rs.slen value) ≥ (2 : Int)) ∧ ((Rs.startsWith value (Rs.pChar '"')) = true)) ∧ ((Rs.endsWith value (Rs.pChar '"')) = true) then (Rs.sliceStr value (1 : Int) ((Rs.slen value) - (1 : Int))) else value)

inductive Gen.iso19111.wkt_import.NameInNode where
  | Present
  | Absent
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt_import.NameInNode.toIdx : Gen.iso19111.wkt_import.NameInNode → Int
  | .Present => 0
  | .Absent => 1

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.children_named {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) (name : String) : (Array Gen.iso19111.wkt_import.WktNode) :=
  self.children.filter (fun (child : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.ci_eq (α := α)) child.value name)

@[nospecialize] def Gen.iso19111.wkt_import.DEGREE_SI {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

@[nospecialize] def Gen.iso19111.wkt_import.REL_UNIT {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.iso19111.wkt_import.US_FOOT {α : Type} [Num α] : α :=
  (12.0 : α) / (39.37 : α)

inductive Gen.iso19111.wkt_import.ParameterSyntax where
  | Wkt
  | Abridged
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt_import.ParameterSyntax.toIdx : Gen.iso19111.wkt_import.ParameterSyntax → Int
  | .Wkt => 0
  | .Abridged => 1

@[nospecialize] def Gen.iso19111.wkt_import.ci_contains {α : Type} [Num α] (text : String) (needle : String) : Bool :=
  Rs.contains (Rs.lower text) (Rs.pStr (Rs.lower needle))

@[nospecialize] def Gen.iso19111.wkt_import.interpolation_code {α : Type} [Num α] (number : α) : (Option Int) := Id.run do
  if (¬ ((Num.isFinite number) = true)) ∨ (¬ Num.eq (number - Num.trunc number) (0.0 : α)) then
    return none
  return (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Num.fixed 0 number)).toOption

@[nospecialize] def Gen.iso19111.wkt_import.matches_any {α : Type} [Num α] (name : String) (keywords : (Array String)) : Bool :=
  keywords.any (fun (keyword : String) => (Gen.iso19111.wkt_import.ci_eq (α := α)) name keyword)

@[nospecialize] def Gen.iso19111.wkt_import.is_geodetic_keyword {α : Type} [Num α] (name : String) : Bool :=
  (Gen.iso19111.wkt_import.matches_any (α := α)) name #["GEODCRS", "GEODETICCRS", "GEOGCRS", "GEOGRAPHICCRS", "GEOGCS", "GEOCCS", "BASEGEODCRS", "BASEGEOGCRS"]

@[nospecialize] def Gen.iso19111.wkt_import.is_crs_keyword {α : Type} [Num α] (name : String) : Bool :=
  ((Gen.iso19111.wkt_import.is_geodetic_keyword (α := α)) name) || ((Gen.iso19111.wkt_import.matches_any (α := α)) name #["PROJCS", "PROJCRS", "PROJECTEDCRS", "VERTCRS", "VERTICALCRS", "VERT_CS",
    "VERTCS", "COMPOUNDCRS", "COMPD_CS", "BOUNDCRS", "ENGCRS", "ENGINEERINGCRS",
    "LOCAL_CS", "TIMECRS", "PARAMETRICCRS", "DERIVEDPROJCRS"])

@[nospecialize] def Gen.iso19111.wkt_import.same_parameter_name {α : Type} [Num α] (left : String) (right : String) : Bool :=
  (let fold := fun (name : String) => String.ofList (((Rs.chars name).filter (fun (ch : Char) => Rs.isAlnum (Rs.cp ch))).flatMap (fun (ch : Char) => #[Rs.lowerU ch])).toList; decide ((fold left) = (fold right)))

inductive Gen.iso19111.wkt_import.AxisFrame where
  | Geocentric
  | Other
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt_import.AxisFrame.toIdx : Gen.iso19111.wkt_import.AxisFrame → Int
  | .Geocentric => 0
  | .Other => 1

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.count_named {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) (name : String) : Int :=
  Int.ofNat (self.children.filter (fun (child : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.ci_eq (α := α)) child.value name)).size

@[nospecialize] def Gen.iso19111.wkt_import.canonical_direction {α : Type} [Num α] (token : String) : (Option String) := Id.run do
  let NAMES : (Array String) := #["north", "northNorthEast", "northEast", "eastNorthEast", "east", "eastSouthEast",
    "southEast", "southSouthEast", "south", "southSouthWest", "southWest", "westSouthWest",
    "west", "westNorthWest", "northWest", "northNorthWest", "up", "down",
    "geocentricX", "geocentricY", "geocentricZ", "columnPositive", "columnNegative", "rowPositive",
    "rowNegative", "displayRight", "displayLeft", "displayUp", "displayDown", "forward",
    "aft", "port", "starboard", "clockwise", "counterClockwise", "towards",
    "awayFrom", "future", "past", "unspecified"]
  match NAMES.find? (fun (name : String) => Rs.eqIgnoreCase name token) with
  | some found =>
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

@[nospecialize] def Gen.iso19111.wkt_import.normalize_axis {α : Type} [Num α] (name : String) : String := Id.run do
  let mut chars := Rs.chars name
  let t'1 := Rs.getO chars 0
  chars := Rs.slice chars 1 (Int.ofNat chars.size)
  match t'1 with
  | some first =>
    let mut out : String := ""
    out := out.push (Rs.upperC first)
    out := out ++ (String.ofList chars.toList)
    return out
  | none =>
    return ""

@[nospecialize] def Gen.iso19111.wkt_import.split_axis {α : Type} [Num α] (designation : String) : (String × String) := Id.run do
  match Rs.rfind designation (Rs.pStr " (") with
  | some open' =>
    if (Rs.endsWith designation (Rs.pChar ')')) = true then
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

@[nospecialize] def Gen.iso19111.wkt_import.is_temporal_cs_type {α : Type} [Num α] (cs_type : String) : Bool :=
  (Gen.iso19111.wkt_import.matches_any (α := α)) cs_type #["temporal", "TemporalDateTime", "TemporalCount", "TemporalMeasure"]

@[nospecialize] def Gen.iso19111.wkt_import.BODY_RELATIVE {α : Type} [Num α] : α :=
  (0.007 : α)

@[nospecialize] def Gen.iso19111.wkt_import.EARTH_RADIUS {α : Type} [Num α] : α :=
  (6375000.0 : α)

@[nospecialize] def Gen.iso19111.wkt_import.canonical_name {α : Type} [Num α] (name : String) : String :=
  String.ofList (((Rs.chars name).filter (fun (ch : Char) => Rs.isAlnum (Rs.cp ch))).flatMap (fun (ch : Char) => #[Rs.lowerU ch])).toList

@[nospecialize] def Gen.iso19111.wkt_import.former_datum_name {α : Type} [Num α] (ensemble : String) : (Option String) :=
  match ensemble with | "World Geodetic System 1984 ensemble" => some "World Geodetic System 1984" | "European Terrestrial Reference System 1989 ensemble" => some "European Terrestrial Reference System 1989" | "Greenland Reference 1996 ensemble" => some "Greenland 1996" | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.dms_prime_meridian {α : Type} [Num α] (name : String) : (Option (Int × α × α)) :=
  (let TABLE : (Array (String × Int × α × α)) := #[("Lisbon", (-9 : Int), (7.0 : α), (54.862 : α)), ("Bogota", (-74 : Int), (4.0 : α), (51.3 : α)), ("Madrid", (-3 : Int), (41.0 : α), (14.55 : α)), ("Rome", (12 : Int), (27.0 : α), (8.4 : α)), ("Bern", (7 : Int), (26.0 : α), (22.5 : α)), ("Jakarta", (106 : Int), (48.0 : α), (27.79 : α)),
    ("Ferro", (-17 : Int), (40.0 : α), (0.0 : α)), ("Brussels", (4 : Int), (22.0 : α), (4.71 : α)), ("Stockholm", (18 : Int), (3.0 : α), (29.8 : α)), ("Athens", (23 : Int), (42.0 : α), (58.815 : α)), ("Oslo", (10 : Int), (43.0 : α), (22.5 : α)), ("Paris RGS", (2 : Int), (20.0 : α), (13.95 : α)),
    ("Paris_RGS", (2 : Int), (20.0 : α), (13.95 : α))]; Option.map (fun ((_, degrees, minutes, seconds) : (String × Int × α × α)) => (degrees, minutes, seconds)) (TABLE.find? (fun ((entry, _, _, _) : (String × Int × α × α)) => decide (entry = name))))

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.value' {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) : String :=
  self.value

inductive Gen.iso19111.wkt_import.PolarVariant where
  | A
  | B
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt_import.PolarVariant.toIdx : Gen.iso19111.wkt_import.PolarVariant → Int
  | .A => 0
  | .B => 1

@[nospecialize] def Gen.iso19111.wkt_import.axes_are {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) (first : String) (second : String) : Bool :=
  (let axes := Gen.iso19111.wkt_import.WktNode.children_named (α := α) node "AXIS"; let direction := fun (index : Int) => Option.map (fun (token : Gen.iso19111.wkt_import.WktNode) => token.value) ((Rs.getO axes index).bind (fun (axis : Gen.iso19111.wkt_import.WktNode) => Rs.getO axis.children (1 : Int))); (decide ((Int.ofNat axes.size) = (2 : Int))) && (match (direction (0 : Int), direction (1 : Int)) with | (some one, some two) => (if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) one first) = true) ∧ (((Gen.iso19111.wkt_import.ci_eq (α := α)) two second) = true)) then true else (match (direction (0 : Int), direction (1 : Int)) with | _ => false)) | _ => (match (direction (0 : Int), direction (1 : Int)) with | _ => false)))

@[nospecialize] def Gen.iso19111.wkt_import.has_center_latitude {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : Bool :=
  node.children.any (fun (child : Gen.iso19111.wkt_import.WktNode) => ((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "PARAMETER") && ((Option.map (fun (name : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) name) "center_latitude") (Rs.getO child.children 0)).getD false))

@[nospecialize] def Gen.iso19111.wkt_import.wkt1_method {α : Type} [Num α] (name : String) : (String × String) :=
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Transverse_Mercator") = true then ("Transverse Mercator", "9807") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Transverse_Mercator_South_Orientated") = true then ("Transverse Mercator (South Orientated)", "9808") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Lambert_Conformal_Conic_1SP") = true then ("Lambert Conic Conformal (1SP)", "9801") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Lambert_Conformal_Conic_2SP") = true then ("Lambert Conic Conformal (2SP)", "9802") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Albers_Conic_Equal_Area") = true then ("Albers Equal Area", "9822") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Mercator_1SP") = true then ("Mercator (variant A)", "9804") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Mercator_2SP") = true then ("Mercator (variant B)", "9805") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Polar_Stereographic") = true then ("Polar Stereographic (variant A)", "9810") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Oblique_Stereographic") = true then ("Oblique Stereographic", "9809") else (if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Hotine_Oblique_Mercator") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Hotine_Oblique_Mercator_Azimuth_Natural_Origin") = true) then ("Hotine Oblique Mercator (variant A)", "9812") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Hotine_Oblique_Mercator_Azimuth_Center") = true then ("Hotine Oblique Mercator (variant B)", "9815") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Krovak") = true then ("Krovak", "9819") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Cassini_Soldner") = true then ("Cassini-Soldner", "9806") else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "Equidistant_Cylindrical") = true then ("Equidistant Cylindrical", "1028") else ("", ""))))))))))))))

@[nospecialize] def Gen.iso19111.wkt_import.has_web_merc_proj4 {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) (projection : Gen.iso19111.wkt_import.WktNode) : Bool := Id.run do
  let some name := Rs.getO projection.children 0
    | return false
  if ¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) (Rs.replace ((Gen.iso19111.wkt_import.strip_quotes (α := α)) name) (Rs.pAny #['_', ' ', '-']) "") "Mercator1SP") = true) then
    return false
  let some extension := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EXTENSION"]
    | return false
  let t'2 := extension.children
  if ¬ ((t'2.size = 2)) then
    return false
  let key := Rs.idx t'2 0
  let value := Rs.idx t'2 1
  if ¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) key) "PROJ4") = true) then
    return false
  let text := (Gen.iso19111.wkt_import.strip_quotes (α := α)) value
  let absent_or := fun (key'3 : String) (expected : String) => (!(Rs.contains text (Rs.pStr key'3))) || (Rs.contains text (Rs.pStr expected))
  return (((#["+proj=merc", "+a=6378137", "+b=6378137", "+lon_0=0", "+x_0=0", "+y_0=0", "+nadgrids=@null"].all (fun (needle : String) => Rs.contains text (Rs.pStr needle))) && (absent_or "+lat_ts=" "+lat_ts=0")) && (absent_or "+k=" "+k=1")) && (absent_or "+units=" "+units=m")

@[nospecialize] def Gen.iso19111.wkt_import.las_geoid_name {α : Type} [Num α] (name : String) (compound_geographic : (Option String)) : (Option String) := Id.run do
  for prefix' in #["NAVD88 - ", "NAVD88 via ", "NAVD88 height - ", "NAVD88 height (ftUS) - "] do
    match Rs.stripPrefix name (Rs.pStr prefix') with
    | some rest =>
      let end' := (Rs.find rest (Rs.pAny #[' ', '('])).getD (Rs.slen rest)
      return some (Rs.sliceStr rest 0 end')
    | _ =>
      pure ()
  if (((Rs.slen name) ≥ (5 : Int)) ∧ ((decide ((Rs.slice (Rs.bytes name) (0 : Int) (5 : Int)).map Rs.lowerI = #[(71 : Int), (101 : Int), (111 : Int), (105 : Int), (100 : Int)].map Rs.lowerI)) = true)) ∧ (((Option.map (fun (geographic : String) => Rs.startsWith geographic (Rs.pStr "NAD83")) compound_geographic).getD false) = true) then
    let compact := String.ofList ((Rs.chars name).filter (fun (ch : Char) => decide (ch ≠ ' '))).toList
    let bytes := Rs.bytes compact
    if ((((Rs.slen compact) ≥ (9 : Int)) ∧ ((decide ((Rs.slice bytes (0 : Int) (7 : Int)).map Rs.lowerI = #[(71 : Int), (101 : Int), (111 : Int), (105 : Int), (100 : Int), (50 : Int), (48 : Int)].map Rs.lowerI)) = true)) ∧ ((Rs.isDigit (Rs.idx bytes (7 : Int))) = true)) ∧ ((Rs.isDigit (Rs.idx bytes (8 : Int))) = true) then
      return some ("Geoid" ++ (Rs.sliceStr compact (7 : Int) (Rs.slen compact)))
    return some compact
  return none

@[nospecialize] def Gen.iso19111.wkt_import.proj4_grids_of {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : (Option String) := do
  let t'1 ← Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EXTENSION"]
  let extension := t'1
  if ((Int.ofNat extension.children.size) = (2 : Int)) ∧ (((Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (0 : Int))) "PROJ4_GRIDS") = true) then
    some ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (1 : Int)))
  else
    none

@[nospecialize] def Gen.iso19111.wkt_import.gdal_hardcoded_geoid {α : Type} [Num α] (name : String) : Bool :=
  (decide (name = "g2003conus.gtx,g2003alaska.gtx,g2003h01.gtx,g2003p01.gtx")) || (decide (name = "g2012a_conus.gtx,g2012a_alaska.gtx,g2012a_guam.gtx,g2012a_hawaii.gtx,g2012a_puertorico.gtx,g2012a_samoa.gtx"))

@[nospecialize] def Gen.iso19111.wkt_import.point_motion_epochs {α : Type} [Num α] (name : String) : (Option (α × α)) := do
  let t'1 ← Rs.splitOnce name (Rs.pStr " from epoch ")
  let (_, rest) := t'1
  let t'2 ← Rs.splitOnce rest (Rs.pStr " to epoch ")
  let (source, target) := t'2
  let t'3 ← (Rs.parseF (Rs.trim source) : Except Unit α).toOption
  let t'4 ← (Rs.parseF (Rs.trim target) : Except Unit α).toOption
  some (t'3, t'4)

@[nospecialize] def Gen.iso19111.wkt_import.ci_starts {α : Type} [Num α] (text : String) (prefix' : String) : Bool :=
  (decide ((Rs.slen text) ≥ (Rs.slen prefix'))) && (decide ((Rs.slice (Rs.bytes text) (0 : Int) (Rs.slen prefix')).map Rs.lowerI = (Rs.bytes prefix').map Rs.lowerI))

@[nospecialize] def Gen.iso19111.wkt_import.skip_space {α : Type} [Num α] (text : String) (index : Int) : Int := Id.run do
  let mut index := index
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (ch : Char) => Rs.isAsciiWs (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0)).getD false) = true) then break
    index := index + (1 : Int)
  return index

@[nospecialize] def Gen.iso19111.wkt_import.guess_dialect {α : Type} [Num α] (input : String) : Gen.iso19111.wkt_import.WktDialect := Id.run do
  let wkt := Rs.trimStartMatches input (Rs.pAny #[' ', '\t', '\r', '\n'])
  if ((Gen.iso19111.wkt_import.ci_starts (α := α)) wkt "VERTCS") = true then
    return Gen.iso19111.wkt_import.WktDialect.Wkt1Esri
  let WKT1 : (Array String) := #["GEOCCS", "GEOGCS", "COMPD_CS", "PROJCS", "VERT_CS", "LOCAL_CS"]
  for keyword in WKT1 do
    if ((Gen.iso19111.wkt_import.ci_starts (α := α)) wkt keyword) = true then
      let lower := Rs.lower wkt
      let gcs := Rs.contains lower (Rs.pStr "geogcs[\"gcs_")
      let no_axis := ((!((Gen.iso19111.wkt_import.ci_starts (α := α)) wkt "LOCAL_CS")) && (!(Rs.contains lower (Rs.pStr "axis[")))) && (!(Rs.contains lower (Rs.pStr "authority[")))
      let rectified := Rs.contains lower (Rs.pStr "parameter[\"rectified_grid_angle")
      if ((gcs = true) ∨ (no_axis = true)) ∧ (¬ (rectified = true)) then
        return Gen.iso19111.wkt_import.WktDialect.Wkt1Esri
      return Gen.iso19111.wkt_import.WktDialect.Wkt1Gdal
  let WKT2019 : (Array String) := #["GEOGCRS", "CONCATENATEDOPERATION", "USAGE", "DYNAMIC", "FRAMEEPOCH", "MODEL",
    "VELOCITYGRID", "ENSEMBLE", "DERIVEDPROJCRS", "BASEPROJCRS", "GEOGRAPHICCRS", "TRF",
    "VRF", "POINTMOTIONOPERATION"]
  let lower := Rs.lower wkt
  for keyword in WKT2019 do
    let needle := Rs.lower keyword
    match Rs.find lower (Rs.pStr needle) with
    | some pos =>
      let after := pos + (Rs.slen needle)
      if (Rs.getO (Rs.bytes wkt) after) = (some (91 : Int)) then
        return Gen.iso19111.wkt_import.WktDialect.Wkt2_2019
    | _ =>
      pure ()
  for needle in #["cs[temporaldatetime,", "cs[temporalcount,", "cs[temporalmeasure,"] do
    if (Rs.contains lower (Rs.pStr needle)) = true then
      return Gen.iso19111.wkt_import.WktDialect.Wkt2_2019
  let WKT2 : (Array String) := #["GEODCRS", "GEODETICCRS", "PROJCRS", "PROJECTEDCRS", "VERTCRS", "VERTICALCRS",
    "COMPOUNDCRS", "BOUNDCRS", "ENGCRS", "ENGINEERINGCRS", "TIMECRS", "PARAMETRICCRS",
    "COORDINATEOPERATION", "CONVERSION", "DATUM", "ELLIPSOID", "BASEGEODCRS", "BASEGEOGCRS"]
  for keyword in WKT2 do
    if ((Gen.iso19111.wkt_import.ci_starts (α := α)) wkt keyword) = true then
      let rest := Rs.sliceStr wkt (Rs.slen keyword) (Rs.slen wkt)
      let rest'1 := Rs.trimStartMatches rest (Rs.pAny #[' ', '\t', '\r', '\n'])
      if (Rs.startsWith rest'1 (Rs.pChar '[')) = true then
        return Gen.iso19111.wkt_import.WktDialect.Wkt2_2015
  return Gen.iso19111.wkt_import.WktDialect.NotWkt

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.children' {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) : (Array Gen.iso19111.wkt_import.WktNode) :=
  self.children

@[nospecialize] def Gen.iso19111.wkt_import.escape_quoted {α : Type} [Num α] (value : String) : String := Id.run do
  if (((Rs.slen value) > (2 : Int)) ∧ ((Rs.startsWith value (Rs.pChar '"')) = true)) ∧ ((Rs.endsWith value (Rs.pChar '"')) = true) then
    let mut out := "\""
    out := out ++ (Rs.replace (Rs.sliceStr value (1 : Int) ((Rs.slen value) - (1 : Int))) (Rs.pChar '"') "\"\"")
    out := out.push '"'
    return out
  else
    return value

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.to_wkt.once {α : Type} [Num α] (rec' : ∀ (self : Gen.iso19111.wkt_import.WktNode), String) (self : Gen.iso19111.wkt_import.WktNode) : String := Id.run do
  let mut out := (Gen.iso19111.wkt_import.escape_quoted (α := α)) self.value
  if ¬ (self.children.isEmpty = true) then
    out := out.push '['
    for (index, child) in self.children.mapIdx fun k x => ((k : Int), x) do
      if index > (0 : Int) then
        out := out.push ','
      out := out ++ (rec' child)
    out := out.push ']'
  return out

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.to_wkt.deep {α : Type} [Num α] (n : Nat) : ∀ (self : Gen.iso19111.wkt_import.WktNode), String :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.wkt_import.WktNode.to_wkt.once (α := α) (Gen.iso19111.wkt_import.WktNode.to_wkt.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.to_wkt {α : Type} [Num α] (self : Gen.iso19111.wkt_import.WktNode) : String :=
  Gen.iso19111.wkt_import.WktNode.to_wkt.once (α := α) (Gen.iso19111.wkt_import.WktNode.to_wkt.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.guess_dialect {α : Type} [Num α] (wkt : String) : Gen.iso19111.wkt_import.WktDialect :=
  (Gen.iso19111.wkt_import.guess_dialect (α := α)) wkt

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.beq.once {α : Type} [Num α] (rec' : ∀ (a b : Gen.iso19111.wkt_import.WktNode), Bool) (a b : Gen.iso19111.wkt_import.WktNode) : Bool :=
  (decide (a.value = b.value)) && (a.children.size == b.children.size && (a.children.zip b.children).all fun x => (rec' x.1 x.2))

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.beq.deep {α : Type} [Num α] (n : Nat) : ∀ (a b : Gen.iso19111.wkt_import.WktNode), Bool :=
  match n with
  | 0 => fun a b => default
  | n + 1 => fun a b => Gen.iso19111.wkt_import.WktNode.beq.once (α := α) (Gen.iso19111.wkt_import.WktNode.beq.deep (α := α) n) a b

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.beq {α : Type} [Num α] (a b : Gen.iso19111.wkt_import.WktNode) : Bool :=
  Gen.iso19111.wkt_import.WktNode.beq.once (α := α) (Gen.iso19111.wkt_import.WktNode.beq.deep (α := α) Rs.loopFuel) a b

end ProjModel
