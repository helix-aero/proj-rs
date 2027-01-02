-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.factory.GridInfo where
  full_name : String
  package_name : String
  url : String
  direct_download : Bool
  open_license : Bool
  available : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.iso19111.factory.GridLookup where
  in_database : Bool
  info : Gen.iso19111.factory.GridInfo
deriving Inhabited, Repr, DecidableEq

structure Gen.iso19111.factory.CrsInfo (α : Type) where
  authority : String
  code : String
  name : String
  type_name : String
  deprecated : Bool
  west_lon : (Option α)
  south_lat : (Option α)
  east_lon : (Option α)
  north_lat : (Option α)
  area_name : String
  projection_method_name : String
  celestial_body_name : String
deriving Inhabited

inductive Gen.iso19111.factory.Attachment where
  | Direct
  | Auxiliary
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.Attachment.toIdx : Gen.iso19111.factory.Attachment → Int
  | .Direct => 0
  | .Auxiliary => 1

inductive Gen.iso19111.factory.Cell (α : Type) where
  | Empty
  | Text (f0 : String)
  | Real (f0 : α)
deriving Inhabited

structure Gen.iso19111.factory.Layout where
  major : Int
  minor : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.factory.LAYOUT_MAJOR {α : Type} [Num α] : Int :=
  (1 : Int)

@[nospecialize] def Gen.iso19111.factory.LAYOUT_MINOR {α : Type} [Num α] : Int :=
  (7 : Int)

@[nospecialize] def Gen.iso19111.factory.MAIN_SCHEMA {α : Type} [Num α] : String :=
  "db_0"

@[nospecialize] def Gen.iso19111.factory.quote_identifier {α : Type} [Num α] (name : String) : String :=
  "\"" ++ (Rs.replace name (Rs.pChar '"') "\"\"") ++ "\""

@[nospecialize] def Gen.iso19111.factory.Cell.empty {α : Type} [Num α] (self : (Gen.iso19111.factory.Cell α)) : Bool :=
  (match self with | Gen.iso19111.factory.Cell.Empty => true | _ => false) || (match self with | Gen.iso19111.factory.Cell.Text value => (if (value.isEmpty = true) then true else (match self with | _ => false)) | _ => (match self with | _ => false))

@[nospecialize] def Gen.iso19111.factory.Cell.text {α : Type} [Num α] (self : (Gen.iso19111.factory.Cell α)) : String :=
  match self with | Gen.iso19111.factory.Cell.Empty => "" | Gen.iso19111.factory.Cell.Text value => value | Gen.iso19111.factory.Cell.Real value => Num.disp value

@[nospecialize] def Gen.iso19111.factory.Cell.flag {α : Type} [Num α] (self : (Gen.iso19111.factory.Cell α)) : Bool :=
  decide ((Gen.iso19111.factory.Cell.text (α := α) self) = "1")

@[nospecialize] def Gen.iso19111.factory.DEGREE_SI {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

@[nospecialize] def Gen.iso19111.factory.ARC_SECOND_SI {α : Type} [Num α] : α :=
  (Gen.iso19111.factory.DEGREE_SI (α := α) : α) / (3600.0 : α)

@[nospecialize] def Gen.iso19111.factory.FACTOR_EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.iso19111.factory.meridian_degrees {α : Type} [Num α] (text : String) : (Option α) := Id.run do
  let text'1 := Rs.trim text
  match Rs.stripSuffix text'1 (Rs.pStr "°W") with
  | some prefix' =>
    return Option.map (fun (value : α) => -value) (Rs.parseF (Rs.trim prefix') : Except Unit α).toOption
  | _ =>
    pure ()
  match Rs.stripSuffix text'1 (Rs.pStr "°E") with
  | some prefix' =>
    return (Rs.parseF (Rs.trim prefix') : Except Unit α).toOption
  | _ =>
    pure ()
  return none

@[nospecialize] def Gen.iso19111.factory.axis_direction {α : Type} [Num α] (orientation : String) : (Except String (String × (Option α))) := do
  let known := #["north", "northNorthEast", "northEast", "eastNorthEast", "east", "eastSouthEast",
    "southEast", "southSouthEast", "south", "southSouthWest", "southWest", "westSouthWest",
    "west", "westNorthWest", "northWest", "northNorthWest", "up", "down",
    "geocentricX", "geocentricY", "geocentricZ", "columnPositive", "columnNegative", "rowPositive",
    "rowNegative", "displayRight", "displayLeft", "displayUp", "displayDown", "forward",
    "aft", "port", "starboard", "clockwise", "counterClockwise", "towards",
    "awayFrom", "future", "past", "unspecified"]
  if (known.contains orientation) = true then
    return (orientation, none)
  if (Rs.startsWith orientation (Rs.pStr "Geocentre > equator/0")) = true then
    return ("geocentricX", none)
  if (Rs.startsWith orientation (Rs.pStr "Geocentre > equator/90")) = true then
    return ("geocentricY", none)
  if orientation = "Geocentre > north pole" then
    return ("geocentricZ", none)
  match Rs.stripPrefix orientation (Rs.pStr "North along ") with
  | some rest =>
    return ("north", (Gen.iso19111.factory.meridian_degrees (α := α)) rest)
  | _ =>
    pure ()
  match Rs.stripPrefix orientation (Rs.pStr "South along ") with
  | some rest =>
    return ("south", (Gen.iso19111.factory.meridian_degrees (α := α)) rest)
  | _ =>
    pure ()
  throw ("unknown axis direction: " ++ orientation)

inductive Gen.iso19111.factory.EnsembleHandling where
  | Keep
  | AsDatum
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.EnsembleHandling.toIdx : Gen.iso19111.factory.EnsembleHandling → Int
  | .Keep => 0
  | .AsDatum => 1

inductive Gen.iso19111.factory.AlternativeGridNames where
  | Official
  | Proj
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.AlternativeGridNames.toIdx : Gen.iso19111.factory.AlternativeGridNames → Int
  | .Official => 0
  | .Proj => 1

inductive Gen.iso19111.factory.ConcatenatedSteps where
  | Allow
  | Forbid
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.ConcatenatedSteps.toIdx : Gen.iso19111.factory.ConcatenatedSteps → Int
  | .Allow => 0
  | .Forbid => 1

@[nospecialize] def Gen.iso19111.factory.optional_text {α : Type} [Num α] (text : String) : (Option String) :=
  if text.isEmpty = true then none else (some text)

@[nospecialize] def Gen.iso19111.factory.accuracy_text {α : Type} [Num α] (cell : (Gen.iso19111.factory.Cell α)) : (Option String) :=
  match cell with | Gen.iso19111.factory.Cell.Real value => (let text := Num.disp value; some (if ((Num.isFinite value) = true) ∧ (¬ ((Rs.contains text (Rs.pChar '.')) = true)) then (text ++ ".0") else text)) | other => (Gen.iso19111.factory.optional_text (α := α)) (Gen.iso19111.factory.Cell.text (α := α) other)

inductive Gen.iso19111.factory.PointMotion where
  | Yes
  | No
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.PointMotion.toIdx : Gen.iso19111.factory.PointMotion → Int
  | .Yes => 0
  | .No => 1

@[nospecialize] def Gen.iso19111.factory.add_type_crs_if_needed {α : Type} [Num α] (text : String) : String :=
  (let proj_text := #["proj=", "+proj=", "+init=", "+title="].any (fun (prefix' : String) => Rs.startsWith text (Rs.pStr prefix')); if (proj_text = true) ∧ (¬ ((Rs.contains text (Rs.pStr "type=crs")) = true)) then (text ++ " +type=crs") else text)

@[nospecialize] def Gen.iso19111.factory.EXPANDING {α : Type} [Num α] : (Array (String × String)) :=
  #[]

inductive Gen.iso19111.factory.GeodeticFilter where
  | Any
  | GeographicOnly
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.GeodeticFilter.toIdx : Gen.iso19111.factory.GeodeticFilter → Int
  | .Any => 0
  | .GeographicOnly => 1

@[nospecialize] def Gen.iso19111.factory.authority_restricts {α : Type} [Num α] (name : String) : Bool :=
  (!name.isEmpty) && (decide (name ≠ "any"))

inductive Gen.iso19111.factory.DeprecatedFilter where
  | Any
  | Only
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.DeprecatedFilter.toIdx : Gen.iso19111.factory.DeprecatedFilter → Int
  | .Any => 0
  | .Only => 1

inductive Gen.iso19111.factory.NameMatch where
  | Exact
  | Approximate
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.NameMatch.toIdx : Gen.iso19111.factory.NameMatch → Int
  | .Exact => 0
  | .Approximate => 1

structure Gen.iso19111.factory.NameRow where
  table : String
  authority : String
  code : String
  matched_name : String
  deprecated : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.factory.name_filter_sql {α : Type} [Num α] (prefix' : String) (filter : String) : String :=
  match filter with | "" => "" | "ensemble" => "AND " ++ prefix' ++ "ensemble_accuracy IS NOT NULL " | "frame" => "AND " ++ prefix' ++ "frame_reference_epoch IS NOT NULL " | crs_type => "AND " ++ prefix' ++ "type = '" ++ crs_type ++ "' "

@[nospecialize] def Gen.iso19111.factory.is_ignored_search_char {α : Type} [Num α] (ch : Char) : Bool :=
  decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '(') ∨ (ch = ')') ∨ (ch = '.') ∨ (ch = '&') ∨ (ch = ','))

@[nospecialize] def Gen.iso19111.factory.canonical_search_name {α : Type} [Num α] (name : String) : String := Id.run do
  let chars := Rs.chars name
  let at' := fun (index : Int) => (Rs.getO chars index).getD '\x00'
  let word_at := fun (index : Int) (word : String) => ((Rs.chars word).mapIdx fun k x => ((k : Int), x)).all (fun ((offset, expected) : (Int × Char)) => decide ((Rs.lowerC (at' (index + offset))) = expected))
  let mut out : String := ""
  let mut i := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (i < (Int.ofNat chars.size)) then break
    let ch := Rs.lowerC (Rs.idx chars i)
    if ((ch = ' ') ∧ ((at' (i + (1 : Int))) = '+')) ∧ ((at' (i + (2 : Int))) = ' ') then
      i := i + (3 : Int)
      continue
    if ((((ch = '1') ∧ (((Option.map (fun (last : Char) => !(Rs.isDigit (Rs.cp last))) ((Rs.chars out).back?)).getD false) = true)) ∧ ((at' (i + (1 : Int))) = '9')) ∧ ((Rs.isDigit (Rs.cp (at' (i + (2 : Int))))) = true)) ∧ ((Rs.isDigit (Rs.cp (at' (i + (3 : Int))))) = true) then
      i := i + (2 : Int)
      continue
    let after_separator := (decide (i > (0 : Int))) && ((Gen.iso19111.factory.is_ignored_search_char (α := α)) (Rs.idx chars (i - (1 : Int))))
    if (after_separator = true) ∧ (((word_at i "zone") = true) ∨ ((word_at i "height") = true)) then
      i := i + (if (word_at i "zone") = true then (4 : Int) else (6 : Int))
      continue
    let after_separator_or_digit := after_separator || ((decide (i > (0 : Int))) && (Rs.isDigit (Rs.cp (Rs.idx chars (i - (1 : Int))))))
    if (after_separator_or_digit = true) ∧ (((word_at i "north") = true) ∨ ((word_at i "south") = true)) then
      out := out.push ch
      i := i + (5 : Int)
      continue
    if ((word_at i "_intlfeet") = true) ∧ ((at' (i + (9 : Int))) = '\x00') then
      out := out ++ "feet"
      break
    if ¬ (((Gen.iso19111.factory.is_ignored_search_char (α := α)) ch) = true) then
      out := out.push ch
    i := i + (1 : Int)
  return out

@[nospecialize] def Gen.iso19111.factory.approximate_name {α : Type} [Num α] (candidate : String) (searched : String) (canonical_searched : String) : Bool :=
  (Rs.contains (Rs.lower candidate) (Rs.pStr (Rs.lower searched))) || (Rs.contains ((Gen.iso19111.factory.canonical_search_name (α := α)) candidate) (Rs.pStr canonical_searched))

@[nospecialize] def Gen.iso19111.factory.canonical_object_name {α : Type} [Num α] (name : String) : String :=
  String.ofList (((Rs.chars name).filter (fun (ch : Char) => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '(') ∨ (ch = ')') ∨ (ch = '.') ∨ (ch = '&') ∨ (ch = ','))))).flatMap (fun (x__ : Char) => #[Rs.lowerU x__])).toList

@[nospecialize] def Gen.iso19111.factory.equivalent_object_name {α : Type} [Num α] (left : String) (right : String) : Bool :=
  decide (((Gen.iso19111.factory.canonical_object_name (α := α)) left) = ((Gen.iso19111.factory.canonical_object_name (α := α)) right))

inductive Gen.iso19111.factory.ObjectType where
  | PrimeMeridian
  | Ellipsoid
  | Datum
  | GeodeticReferenceFrame
  | DynamicGeodeticReferenceFrame
  | VerticalReferenceFrame
  | DynamicVerticalReferenceFrame
  | EngineeringDatum
  | Crs
  | GeodeticCrs
  | GeocentricCrs
  | GeographicCrs
  | Geographic2dCrs
  | Geographic3dCrs
  | ProjectedCrs
  | VerticalCrs
  | CompoundCrs
  | EngineeringCrs
  | DerivedProjectedCrs
  | CoordinateOperation
  | Conversion
  | Transformation
  | ConcatenatedOperation
  | DatumEnsemble
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.ObjectType.toIdx : Gen.iso19111.factory.ObjectType → Int
  | .PrimeMeridian => 0
  | .Ellipsoid => 1
  | .Datum => 2
  | .GeodeticReferenceFrame => 3
  | .DynamicGeodeticReferenceFrame => 4
  | .VerticalReferenceFrame => 5
  | .DynamicVerticalReferenceFrame => 6
  | .EngineeringDatum => 7
  | .Crs => 8
  | .GeodeticCrs => 9
  | .GeocentricCrs => 10
  | .GeographicCrs => 11
  | .Geographic2dCrs => 12
  | .Geographic3dCrs => 13
  | .ProjectedCrs => 14
  | .VerticalCrs => 15
  | .CompoundCrs => 16
  | .EngineeringCrs => 17
  | .DerivedProjectedCrs => 18
  | .CoordinateOperation => 19
  | .Conversion => 20
  | .Transformation => 21
  | .ConcatenatedOperation => 22
  | .DatumEnsemble => 23

@[nospecialize] def Gen.iso19111.factory.name_keys {α : Type} [Num α] (types : (Array Gen.iso19111.factory.ObjectType)) (name : String) : (Array String) := Id.run do
  let hide_vertical := Rs.startsWith name (Rs.pStr "D_")
  if types.isEmpty = true then
    let mut keys := #["prime_meridian", "ellipsoid", "geodetic_datum", "engineering_datum", "geodetic_crs", "projected_crs",
    "derived_projected_crs", "vertical_crs", "compound_crs", "engineering_crs", "conversion", "helmert_transformation",
    "grid_transformation", "other_transformation", "concatenated_operation"]
    if ¬ (hide_vertical = true) then
      keys := keys.push "vertical_datum"
    return keys
  let mut keys : (Array String) := #[]
  if True then
    let kind := Gen.iso19111.factory.ObjectType.PrimeMeridian
    let found := #["prime_meridian"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.Ellipsoid
    let found := #["ellipsoid"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.Datum
    let found := if hide_vertical = true then #["geodetic_datum"] else #["geodetic_datum", "vertical_datum", "engineering_datum"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame
    let found := #["geodetic_datum"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.DynamicGeodeticReferenceFrame
    let found := #["geodetic_datum:frame"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.VerticalReferenceFrame
    let found := #["vertical_datum"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.DynamicVerticalReferenceFrame
    let found := #["vertical_datum:frame"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.EngineeringDatum
    let found := #["engineering_datum"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.DatumEnsemble
    let found := #["geodetic_datum:ensemble", "vertical_datum:ensemble"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.Crs
    let found := #["geodetic_crs", "projected_crs", "vertical_crs", "compound_crs", "engineering_crs", "derived_projected_crs"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.GeodeticCrs
    let found := #["geodetic_crs"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.GeocentricCrs
    let found := #["geodetic_crs:geocentric"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.GeographicCrs
    let found := #["geodetic_crs:geographic 2D", "geodetic_crs:geographic 3D"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.Geographic2dCrs
    let found := #["geodetic_crs:geographic 2D"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.Geographic3dCrs
    let found := #["geodetic_crs:geographic 3D"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.ProjectedCrs
    let found := #["projected_crs"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.DerivedProjectedCrs
    let found := #["derived_projected_crs"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.VerticalCrs
    let found := #["vertical_crs"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.CompoundCrs
    let found := #["compound_crs"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.EngineeringCrs
    let found := #["engineering_crs"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.CoordinateOperation
    let found := #["conversion", "helmert_transformation", "grid_transformation", "other_transformation", "concatenated_operation"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.Conversion
    let found := #["conversion"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.Transformation
    let found := #["helmert_transformation", "grid_transformation", "other_transformation"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  if True then
    let kind := Gen.iso19111.factory.ObjectType.ConcatenatedOperation
    let found := #["concatenated_operation"]
    if True then
      if (types.contains kind) = true then
        for key in found do
          if ¬ ((keys.contains key) = true) then
            keys := keys.push key
  return keys

@[nospecialize] def Gen.iso19111.factory.canonical_datum_key {α : Type} [Num α] (name : String) : String :=
  String.ofList (((Rs.chars name).filter (fun (ch : Char) => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-'))))).flatMap (fun (ch : Char) => #[Rs.lowerU ch])).toList

@[nospecialize] def Gen.iso19111.factory.genuine_table {α : Type} [Num α] (table : String) : String :=
  if (table = "geographic_2D_crs") ∨ (table = "geographic_3D_crs") then "geodetic_crs" else table

inductive Gen.iso19111.factory.GridAvailabilityUse where
  | UseForSorting
  | IgnoreGridAvailability
  | KnownAvailable
  | DiscardIfMissing
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.GridAvailabilityUse.toIdx : Gen.iso19111.factory.GridAvailabilityUse → Int
  | .UseForSorting => 0
  | .IgnoreGridAvailability => 1
  | .KnownAvailable => 2
  | .DiscardIfMissing => 3

@[nospecialize] def Gen.iso19111.factory.license_flag {α : Type} [Num α] (primary : (Gen.iso19111.factory.Cell α)) (fallback : (Gen.iso19111.factory.Cell α)) : Bool :=
  if (Gen.iso19111.factory.Cell.empty (α := α) primary) = true then (decide ((Gen.iso19111.factory.Cell.text (α := α) fallback) = "1")) else (decide ((Gen.iso19111.factory.Cell.text (α := α) primary) = "1"))

inductive Gen.iso19111.factory.BallparkUse where
  | Allow
  | Forbid
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.BallparkUse.toIdx : Gen.iso19111.factory.BallparkUse → Int
  | .Allow => 0
  | .Forbid => 1

inductive Gen.iso19111.factory.CrsExtentUse where
  | Ignore
  | Both
  | Intersection
  | Smallest
deriving Repr, DecidableEq
instance : Inhabited Gen.iso19111.factory.CrsExtentUse := ⟨.Smallest⟩
def Gen.iso19111.factory.CrsExtentUse.toIdx : Gen.iso19111.factory.CrsExtentUse → Int
  | .Ignore => 0
  | .Both => 1
  | .Intersection => 2
  | .Smallest => 3

inductive Gen.iso19111.factory.IntermediateCrsUse where
  | Allow
  | Never
  | Always
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.IntermediateCrsUse.toIdx : Gen.iso19111.factory.IntermediateCrsUse → Int
  | .Allow => 0
  | .Never => 1
  | .Always => 2

inductive Gen.iso19111.factory.RegistryUse where
  | Database
  | None
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.RegistryUse.toIdx : Gen.iso19111.factory.RegistryUse → Int
  | .Database => 0
  | .None => 1

inductive Gen.iso19111.factory.SpatialCriterion where
  | StrictContainment
  | PartialIntersection
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.SpatialCriterion.toIdx : Gen.iso19111.factory.SpatialCriterion → Int
  | .StrictContainment => 0
  | .PartialIntersection => 1

inductive Gen.iso19111.factory.SupersededOperations where
  | Keep
  | Discard
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.SupersededOperations.toIdx : Gen.iso19111.factory.SupersededOperations → Int
  | .Keep => 0
  | .Discard => 1

@[nospecialize] def Gen.iso19111.factory.canonical_authority {α : Type} [Num α] (name : String) : String := Id.run do
  for known in #["EPSG", "ESRI", "PROJ"] do
    if (Rs.eqIgnoreCase name known) = true then
      return known
  return name

structure Gen.iso19111.factory.CoordinateOperationFactory where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create {α : Type} [Num α] : Gen.iso19111.factory.CoordinateOperationFactory :=
  Gen.iso19111.factory.CoordinateOperationFactory.mk

structure Gen.iso19111.factory.Epochs (α : Type) where
  source : (Option α)
  target : (Option α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.GUARD_SKIP_HORIZONTAL {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.iso19111.factory.Epochs.differing {α : Type} [Num α] (self : (Gen.iso19111.factory.Epochs α)) : (Option (α × α)) :=
  (let t'1 := (self.source, self.target); match t'1 with | (some source, some target) => (if (¬ Num.eq source target) then (some (source, target)) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))

structure Gen.iso19111.factory.GridDescription where
  short_name : String
  info : Gen.iso19111.factory.GridInfo
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.factory.GUARD_DATUM_PIVOT {α : Type} [Num α] : Int :=
  (8 : Int)

inductive Gen.iso19111.factory.RegistrySearch where
  | Forward
  | ForwardWithoutSuperseded
  | Both
  | BothKeepingSuperseded
  | IntoTarget
  | IntoTargetKeepingSuperseded
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.RegistrySearch.toIdx : Gen.iso19111.factory.RegistrySearch → Int
  | .Forward => 0
  | .ForwardWithoutSuperseded => 1
  | .Both => 2
  | .BothKeepingSuperseded => 3
  | .IntoTarget => 4
  | .IntoTargetKeepingSuperseded => 5

@[nospecialize] def Gen.iso19111.factory.GUARD_ALTERNATIVE_GEOG {α : Type} [Num α] : Int :=
  (2 : Int)

@[nospecialize] def Gen.iso19111.factory.GUARD_VERTICAL_INTERMEDIATE {α : Type} [Num α] : Int :=
  (1 : Int)

@[nospecialize] def Gen.iso19111.factory.GUARD_VERTICAL_PIVOT {α : Type} [Num α] : Int :=
  (16 : Int)

@[nospecialize] def Gen.iso19111.factory.Epochs.swapped {α : Type} [Num α] (self : (Gen.iso19111.factory.Epochs α)) : (Gen.iso19111.factory.Epochs α) :=
  ({ source := self.target, target := self.source } : (Gen.iso19111.factory.Epochs α))

@[nospecialize] def Gen.iso19111.factory.GUARD_ENGINEERING_INTERMEDIATE {α : Type} [Num α] : Int :=
  (128 : Int)

@[nospecialize] def Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE {α : Type} [Num α] : Int :=
  (4 : Int)

inductive Gen.iso19111.factory.PivotScope where
  | Operations
  | Listed (f0 : (Array (String × String)))
deriving Inhabited, Repr, DecidableEq

inductive Gen.iso19111.factory.IntermediateSearch where
  | Datums
  | CrsCodes
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.IntermediateSearch.toIdx : Gen.iso19111.factory.IntermediateSearch → Int
  | .Datums => 0
  | .CrsCodes => 1

@[nospecialize] def Gen.iso19111.factory.GUARD_GEOG_ALTERNATIVE {α : Type} [Num α] : Int :=
  (32 : Int)

inductive Gen.iso19111.factory.GeodeticNature where
  | Geographic2D
  | Geographic3D
  | Geocentric
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.GeodeticNature.toIdx : Gen.iso19111.factory.GeodeticNature → Int
  | .Geographic2D => 0
  | .Geographic3D => 1
  | .Geocentric => 2

@[nospecialize] def Gen.iso19111.factory.GeodeticNature.sql_type {α : Type} [Num α] (self : Gen.iso19111.factory.GeodeticNature) : String :=
  match self with | Gen.iso19111.factory.GeodeticNature.Geographic2D => "geographic 2D" | Gen.iso19111.factory.GeodeticNature.Geographic3D => "geographic 3D" | Gen.iso19111.factory.GeodeticNature.Geocentric => "geocentric"

@[nospecialize] def Gen.iso19111.factory.EPSG_METHOD_LCC_2SP {α : Type} [Num α] : Int :=
  (9802 : Int)

@[nospecialize] def Gen.iso19111.factory.EPSG_PARAMETER_EASTING_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8826 : Int)

@[nospecialize] def Gen.iso19111.factory.EPSG_PARAMETER_FALSE_EASTING {α : Type} [Num α] : Int :=
  (8806 : Int)

@[nospecialize] def Gen.iso19111.factory.EPSG_PARAMETER_LAT_1ST_STD_PARALLEL {α : Type} [Num α] : Int :=
  (8823 : Int)

@[nospecialize] def Gen.iso19111.factory.EPSG_PARAMETER_LAT_2ND_STD_PARALLEL {α : Type} [Num α] : Int :=
  (8824 : Int)

@[nospecialize] def Gen.iso19111.factory.escape_like {α : Type} [Num α] (text : String) : String :=
  Rs.replace (Rs.replace (Rs.replace text (Rs.pChar '\\') "\\\\") (Rs.pChar '_') "\\_") (Rs.pChar '%') "\\%"

@[nospecialize] def Gen.iso19111.factory.EPSG_METHOD_POPULAR_VISUALISATION_PSEUDO_MERCATOR {α : Type} [Num α] : Int :=
  (1024 : Int)

@[nospecialize] def Gen.iso19111.factory.Attachment.main_schema {α : Type} [Num α] (self : Gen.iso19111.factory.Attachment) : String :=
  match self with | Gen.iso19111.factory.Attachment.Direct => "" | Gen.iso19111.factory.Attachment.Auxiliary => "db_0."

inductive Gen.iso19111.factory.DeprecatedCodes where
  | Included
  | Excluded
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.DeprecatedCodes.toIdx : Gen.iso19111.factory.DeprecatedCodes → Int
  | .Included => 0
  | .Excluded => 1

@[nospecialize] def Gen.iso19111.factory.ObjectType.sql {α : Type} [Num α] (self : Gen.iso19111.factory.ObjectType) : String :=
  match self with | Gen.iso19111.factory.ObjectType.PrimeMeridian => "SELECT code FROM prime_meridian WHERE " | Gen.iso19111.factory.ObjectType.Ellipsoid => "SELECT code FROM ellipsoid WHERE " | Gen.iso19111.factory.ObjectType.Datum => "SELECT code FROM object_view WHERE table_name IN ('geodetic_datum', 'vertical_datum', 'engineering_datum') AND " | Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame => "SELECT code FROM geodetic_datum WHERE " | Gen.iso19111.factory.ObjectType.DynamicGeodeticReferenceFrame => "SELECT code FROM geodetic_datum WHERE frame_reference_epoch IS NOT NULL AND " | Gen.iso19111.factory.ObjectType.VerticalReferenceFrame => "SELECT code FROM vertical_datum WHERE " | Gen.iso19111.factory.ObjectType.DynamicVerticalReferenceFrame => "SELECT code FROM vertical_datum WHERE frame_reference_epoch IS NOT NULL AND " | Gen.iso19111.factory.ObjectType.EngineeringDatum => "SELECT code FROM engineering_datum WHERE " | Gen.iso19111.factory.ObjectType.Crs => "SELECT code FROM crs_view WHERE " | Gen.iso19111.factory.ObjectType.GeodeticCrs => "SELECT code FROM geodetic_crs WHERE " | Gen.iso19111.factory.ObjectType.GeocentricCrs => "SELECT code FROM geodetic_crs WHERE type = 'geocentric' AND " | Gen.iso19111.factory.ObjectType.GeographicCrs => "SELECT code FROM geodetic_crs WHERE type IN ('geographic 2D', 'geographic 3D') AND " | Gen.iso19111.factory.ObjectType.Geographic2dCrs => "SELECT code FROM geodetic_crs WHERE type = 'geographic 2D' AND " | Gen.iso19111.factory.ObjectType.Geographic3dCrs => "SELECT code FROM geodetic_crs WHERE type = 'geographic 3D' AND " | Gen.iso19111.factory.ObjectType.ProjectedCrs => "SELECT code FROM projected_crs WHERE " | Gen.iso19111.factory.ObjectType.VerticalCrs => "SELECT code FROM vertical_crs WHERE " | Gen.iso19111.factory.ObjectType.CompoundCrs => "SELECT code FROM compound_crs WHERE " | Gen.iso19111.factory.ObjectType.EngineeringCrs => "SELECT code FROM engineering_crs WHERE " | Gen.iso19111.factory.ObjectType.DerivedProjectedCrs => "SELECT code FROM derived_projected_crs WHERE " | Gen.iso19111.factory.ObjectType.CoordinateOperation => "SELECT code FROM coordinate_operation_with_conversion_view WHERE " | Gen.iso19111.factory.ObjectType.Conversion => "SELECT code FROM conversion WHERE " | Gen.iso19111.factory.ObjectType.Transformation => "SELECT code FROM coordinate_operation_view WHERE table_name != 'concatenated_operation' AND " | Gen.iso19111.factory.ObjectType.ConcatenatedOperation => "SELECT code FROM concatenated_operation WHERE " | Gen.iso19111.factory.ObjectType.DatumEnsemble => "SELECT code FROM object_view WHERE table_name IN ('geodetic_datum', 'vertical_datum') AND type = 'ensemble' AND "

structure Gen.iso19111.factory.CelestialBodyInfo where
  authority : String
  name : String
deriving Inhabited, Repr, DecidableEq

structure Gen.iso19111.factory.UnitInfo (α : Type) where
  authority : String
  code : String
  name : String
  category : String
  conv_factor : α
  proj_short_name : String
  deprecated : Bool
deriving Inhabited

structure Gen.iso19111.factory.OfficialName where
  name : String
  table_name : String
  auth_name : String
  code : String
deriving Inhabited, Repr, DecidableEq

inductive Gen.iso19111.factory.NameSpelling where
  | Exact
  | Equivalent
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.factory.NameSpelling.toIdx : Gen.iso19111.factory.NameSpelling → Int
  | .Exact => 0
  | .Equivalent => 1

@[nospecialize] def Gen.iso19111.factory.CrsInfo.object_type {α : Type} [Num α] (self : (Gen.iso19111.factory.CrsInfo α)) : Gen.iso19111.factory.ObjectType :=
  match self.type_name with | "geographic 2D" => Gen.iso19111.factory.ObjectType.Geographic2dCrs | "geographic 3D" => Gen.iso19111.factory.ObjectType.Geographic3dCrs | "geocentric" => Gen.iso19111.factory.ObjectType.GeocentricCrs | "projected" => Gen.iso19111.factory.ObjectType.ProjectedCrs | "vertical" => Gen.iso19111.factory.ObjectType.VerticalCrs | "compound" => Gen.iso19111.factory.ObjectType.CompoundCrs | "engineering" => Gen.iso19111.factory.ObjectType.EngineeringCrs | "derived projected" => Gen.iso19111.factory.ObjectType.DerivedProjectedCrs | _ => Gen.iso19111.factory.ObjectType.GeodeticCrs

structure Gen.iso19111.factory.GeodeticComponents (α : Type) where
  crs_name : (Option String)
  datum_name : (Option String)
  ellipsoid_name : (Option String)
  semi_major_metre : α
  inverse_flattening : α
  prime_meridian_name : (Option String)
  prime_meridian_offset : α
  angular_unit_name : (Option String)
  angular_unit_to_radian : α
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.object_name {α : Type} [Num α] (name : (Option String)) : (String × Bool) :=
  (let name'1 := name.getD "unnamed"; match Rs.stripSuffix name'1 (Rs.pStr " (deprecated)") with | some stripped => (stripped, true) | none => (name'1, false))

@[nospecialize] def Gen.iso19111.factory.Epochs.beq {α : Type} [Num α] (a b : (Gen.iso19111.factory.Epochs α)) : Bool :=
  (match a.source, b.source with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.target, b.target with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false)

@[nospecialize] def Gen.iso19111.factory.UnitInfo.beq {α : Type} [Num α] (a b : (Gen.iso19111.factory.UnitInfo α)) : Bool :=
  (decide (a.authority = b.authority)) && (decide (a.code = b.code)) && (decide (a.name = b.name)) && (decide (a.category = b.category)) && (decide (Num.eq a.conv_factor b.conv_factor)) && (decide (a.proj_short_name = b.proj_short_name)) && (decide (a.deprecated = b.deprecated))

end ProjModel
