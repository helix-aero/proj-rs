-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.parammap

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.factory

structure CrsInfo (α : Type) where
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

def DEGREE_SI {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

def ARC_SECOND_SI {α : Type} [Num α] : α :=
  (Gen.iso19111.factory.DEGREE_SI (α := α) : α) / (3600.0 : α)

inductive AlternativeGridNames where
  | Official
  | Proj
deriving Inhabited, Repr, DecidableEq
def AlternativeGridNames.toIdx : AlternativeGridNames → Int
  | .Official => 0
  | .Proj => 1

inductive Attachment where
  | Direct
  | Auxiliary
deriving Inhabited, Repr, DecidableEq
def Attachment.toIdx : Attachment → Int
  | .Direct => 0
  | .Auxiliary => 1

def Attachment.main_schema {α : Type} [Num α] (self : Gen.iso19111.factory.Attachment) : String :=
  match self with | Gen.iso19111.factory.Attachment.Direct => "" | Gen.iso19111.factory.Attachment.Auxiliary => "db_0."

inductive BallparkUse where
  | Allow
  | Forbid
deriving Inhabited, Repr, DecidableEq
def BallparkUse.toIdx : BallparkUse → Int
  | .Allow => 0
  | .Forbid => 1

structure CelestialBodyInfo where
  authority : String
  name : String
deriving Inhabited, Repr, DecidableEq

inductive Cell (α : Type) where
  | Empty
  | Text (f0 : String)
  | Real (f0 : α)
deriving Inhabited

def Cell.empty {α : Type} [Num α] (self : (Gen.iso19111.factory.Cell α)) : Bool :=
  (match self with | Gen.iso19111.factory.Cell.Empty => true | _ => false) || (match self with | Gen.iso19111.factory.Cell.Text value => value.isEmpty | _ => false)

def Cell.f64 {α : Type} [Num α] (self : (Gen.iso19111.factory.Cell α)) : (Except Gen.iso19111.model.FactoryError α) :=
  match self with | Gen.iso19111.factory.Cell.Real value => .ok value | Gen.iso19111.factory.Cell.Text value => Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("expected a number, got " ++ value)) (Rs.parseF value : Except Unit α) | Gen.iso19111.factory.Cell.Empty => .error (Gen.iso19111.model.FactoryError.Invalid "expected a number")

def Cell.text {α : Type} [Num α] (self : (Gen.iso19111.factory.Cell α)) : String :=
  match self with | Gen.iso19111.factory.Cell.Empty => "" | Gen.iso19111.factory.Cell.Text value => value | Gen.iso19111.factory.Cell.Real value => "{value}"

def Cell.flag {α : Type} [Num α] (self : (Gen.iso19111.factory.Cell α)) : Bool :=
  decide ((Gen.iso19111.factory.Cell.text (α := α) self) = "1")

inductive ConcatenatedSteps where
  | Allow
  | Forbid
deriving Inhabited, Repr, DecidableEq
def ConcatenatedSteps.toIdx : ConcatenatedSteps → Int
  | .Allow => 0
  | .Forbid => 1

structure CoordinateOperationFactory where
deriving Inhabited, Repr, DecidableEq

inductive CrsExtentUse where
  | Ignore
  | Both
  | Intersection
  | Smallest
deriving Inhabited, Repr, DecidableEq
def CrsExtentUse.toIdx : CrsExtentUse → Int
  | .Ignore => 0
  | .Both => 1
  | .Intersection => 2
  | .Smallest => 3

inductive ObjectType where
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
def ObjectType.toIdx : ObjectType → Int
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

def CrsInfo.object_type {α : Type} [Num α] (self : (Gen.iso19111.factory.CrsInfo α)) : Gen.iso19111.factory.ObjectType :=
  match self.type_name with | "geographic 2D" => Gen.iso19111.factory.ObjectType.Geographic2dCrs | "geographic 3D" => Gen.iso19111.factory.ObjectType.Geographic3dCrs | "geocentric" => Gen.iso19111.factory.ObjectType.GeocentricCrs | "projected" => Gen.iso19111.factory.ObjectType.ProjectedCrs | "vertical" => Gen.iso19111.factory.ObjectType.VerticalCrs | "compound" => Gen.iso19111.factory.ObjectType.CompoundCrs | "engineering" => Gen.iso19111.factory.ObjectType.EngineeringCrs | "derived projected" => Gen.iso19111.factory.ObjectType.DerivedProjectedCrs | _ => Gen.iso19111.factory.ObjectType.GeodeticCrs

structure DatumTrfm (α : Type) where
  situation : String
  table : String
  auth : String
  code : String
  bbox : (Gen.iso19111.model.BoundingBox α)
deriving Inhabited

def DatumTrfm.key {α : Type} [Num α] (self : (Gen.iso19111.factory.DatumTrfm α)) : (String × String × String) :=
  (self.table, self.auth, self.code)

inductive DeprecatedCodes where
  | Included
  | Excluded
deriving Inhabited, Repr, DecidableEq
def DeprecatedCodes.toIdx : DeprecatedCodes → Int
  | .Included => 0
  | .Excluded => 1

inductive DeprecatedFilter where
  | Any
  | Only
deriving Inhabited, Repr, DecidableEq
def DeprecatedFilter.toIdx : DeprecatedFilter → Int
  | .Any => 0
  | .Only => 1

def EPSG_METHOD_LCC_2SP {α : Type} [Num α] : Int :=
  (9802 : Int)

def EPSG_METHOD_POPULAR_VISUALISATION_PSEUDO_MERCATOR {α : Type} [Num α] : Int :=
  (1024 : Int)

def EPSG_PARAMETER_EASTING_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8826 : Int)

def EPSG_PARAMETER_FALSE_EASTING {α : Type} [Num α] : Int :=
  (8806 : Int)

def EPSG_PARAMETER_LAT_1ST_STD_PARALLEL {α : Type} [Num α] : Int :=
  (8823 : Int)

def EPSG_PARAMETER_LAT_2ND_STD_PARALLEL {α : Type} [Num α] : Int :=
  (8824 : Int)

inductive EnsembleHandling where
  | Keep
  | AsDatum
deriving Inhabited, Repr, DecidableEq
def EnsembleHandling.toIdx : EnsembleHandling → Int
  | .Keep => 0
  | .AsDatum => 1

structure Epochs (α : Type) where
  source : (Option α)
  target : (Option α)
deriving Inhabited

def Epochs.beq {α : Type} [Num α] (a b : (Gen.iso19111.factory.Epochs α)) : Bool :=
  (match a.source, b.source with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.target, b.target with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false)

def Epochs.differing {α : Type} [Num α] (self : (Gen.iso19111.factory.Epochs α)) : (Option (α × α)) :=
  match (self.source, self.target) with | (.some source, .some target) => some (source, target) | _ => none

def Epochs.swapped {α : Type} [Num α] (self : (Gen.iso19111.factory.Epochs α)) : (Gen.iso19111.factory.Epochs α) :=
  ({ source := self.target, target := self.source } : (Gen.iso19111.factory.Epochs α))

def FACTOR_EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def GUARD_ALTERNATIVE_GEOG {α : Type} [Num α] : Int :=
  (2 : Int)

def GUARD_DATUM_INTERMEDIATE {α : Type} [Num α] : Int :=
  (4 : Int)

def GUARD_DATUM_PIVOT {α : Type} [Num α] : Int :=
  (8 : Int)

def GUARD_ENGINEERING_INTERMEDIATE {α : Type} [Num α] : Int :=
  (128 : Int)

def GUARD_GEOG_ALTERNATIVE {α : Type} [Num α] : Int :=
  (32 : Int)

def GUARD_SKIP_HORIZONTAL {α : Type} [Num α] : Int :=
  (64 : Int)

def GUARD_VERTICAL_INTERMEDIATE {α : Type} [Num α] : Int :=
  (1 : Int)

def GUARD_VERTICAL_PIVOT {α : Type} [Num α] : Int :=
  (16 : Int)

structure GeodeticComponents (α : Type) where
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

inductive GeodeticFilter where
  | Any
  | GeographicOnly
deriving Inhabited, Repr, DecidableEq
def GeodeticFilter.toIdx : GeodeticFilter → Int
  | .Any => 0
  | .GeographicOnly => 1

inductive GeodeticNature where
  | Geographic2D
  | Geographic3D
  | Geocentric
deriving Inhabited, Repr, DecidableEq
def GeodeticNature.toIdx : GeodeticNature → Int
  | .Geographic2D => 0
  | .Geographic3D => 1
  | .Geocentric => 2

def GeodeticNature.sql_type {α : Type} [Num α] (self : Gen.iso19111.factory.GeodeticNature) : String :=
  match self with | Gen.iso19111.factory.GeodeticNature.Geographic2D => "geographic 2D" | Gen.iso19111.factory.GeodeticNature.Geographic3D => "geographic 3D" | Gen.iso19111.factory.GeodeticNature.Geocentric => "geocentric"

inductive GridAvailabilityUse where
  | UseForSorting
  | IgnoreGridAvailability
  | KnownAvailable
  | DiscardIfMissing
deriving Inhabited, Repr, DecidableEq
def GridAvailabilityUse.toIdx : GridAvailabilityUse → Int
  | .UseForSorting => 0
  | .IgnoreGridAvailability => 1
  | .KnownAvailable => 2
  | .DiscardIfMissing => 3

structure GridInfo where
  full_name : String
  package_name : String
  url : String
  direct_download : Bool
  open_license : Bool
  available : Bool
deriving Inhabited, Repr, DecidableEq

structure GridDescription where
  short_name : String
  info : Gen.iso19111.factory.GridInfo
deriving Inhabited, Repr, DecidableEq

structure GridLookup where
  in_database : Bool
  info : Gen.iso19111.factory.GridInfo
deriving Inhabited, Repr, DecidableEq

inductive IntermediateCrsUse where
  | Allow
  | Never
  | Always
deriving Inhabited, Repr, DecidableEq
def IntermediateCrsUse.toIdx : IntermediateCrsUse → Int
  | .Allow => 0
  | .Never => 1
  | .Always => 2

def LAYOUT_MAJOR {α : Type} [Num α] : Int :=
  (1 : Int)

def LAYOUT_MINOR {α : Type} [Num α] : Int :=
  (7 : Int)

structure Layout where
  major : Int
  minor : Int
deriving Inhabited, Repr, DecidableEq

def MAIN_SCHEMA {α : Type} [Num α] : String :=
  "db_0"

inductive NameMatch where
  | Exact
  | Approximate
deriving Inhabited, Repr, DecidableEq
def NameMatch.toIdx : NameMatch → Int
  | .Exact => 0
  | .Approximate => 1

structure NameRow where
  table : String
  authority : String
  code : String
  matched_name : String
  deprecated : Bool
deriving Inhabited, Repr, DecidableEq

inductive NameSpelling where
  | Exact
  | Equivalent
deriving Inhabited, Repr, DecidableEq
def NameSpelling.toIdx : NameSpelling → Int
  | .Exact => 0
  | .Equivalent => 1

def ObjectType.sql {α : Type} [Num α] (self : Gen.iso19111.factory.ObjectType) : String :=
  match self with | Gen.iso19111.factory.ObjectType.PrimeMeridian => "SELECT code FROM prime_meridian WHERE " | Gen.iso19111.factory.ObjectType.Ellipsoid => "SELECT code FROM ellipsoid WHERE " | Gen.iso19111.factory.ObjectType.Datum => "SELECT code FROM object_view WHERE table_name IN ('geodetic_datum', 'vertical_datum', 'engineering_datum') AND " | Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame => "SELECT code FROM geodetic_datum WHERE " | Gen.iso19111.factory.ObjectType.DynamicGeodeticReferenceFrame => "SELECT code FROM geodetic_datum WHERE frame_reference_epoch IS NOT NULL AND " | Gen.iso19111.factory.ObjectType.VerticalReferenceFrame => "SELECT code FROM vertical_datum WHERE " | Gen.iso19111.factory.ObjectType.DynamicVerticalReferenceFrame => "SELECT code FROM vertical_datum WHERE frame_reference_epoch IS NOT NULL AND " | Gen.iso19111.factory.ObjectType.EngineeringDatum => "SELECT code FROM engineering_datum WHERE " | Gen.iso19111.factory.ObjectType.Crs => "SELECT code FROM crs_view WHERE " | Gen.iso19111.factory.ObjectType.GeodeticCrs => "SELECT code FROM geodetic_crs WHERE " | Gen.iso19111.factory.ObjectType.GeocentricCrs => "SELECT code FROM geodetic_crs WHERE type = 'geocentric' AND " | Gen.iso19111.factory.ObjectType.GeographicCrs => "SELECT code FROM geodetic_crs WHERE type IN ('geographic 2D', 'geographic 3D') AND " | Gen.iso19111.factory.ObjectType.Geographic2dCrs => "SELECT code FROM geodetic_crs WHERE type = 'geographic 2D' AND " | Gen.iso19111.factory.ObjectType.Geographic3dCrs => "SELECT code FROM geodetic_crs WHERE type = 'geographic 3D' AND " | Gen.iso19111.factory.ObjectType.ProjectedCrs => "SELECT code FROM projected_crs WHERE " | Gen.iso19111.factory.ObjectType.VerticalCrs => "SELECT code FROM vertical_crs WHERE " | Gen.iso19111.factory.ObjectType.CompoundCrs => "SELECT code FROM compound_crs WHERE " | Gen.iso19111.factory.ObjectType.EngineeringCrs => "SELECT code FROM engineering_crs WHERE " | Gen.iso19111.factory.ObjectType.DerivedProjectedCrs => "SELECT code FROM derived_projected_crs WHERE " | Gen.iso19111.factory.ObjectType.CoordinateOperation => "SELECT code FROM coordinate_operation_with_conversion_view WHERE " | Gen.iso19111.factory.ObjectType.Conversion => "SELECT code FROM conversion WHERE " | Gen.iso19111.factory.ObjectType.Transformation => "SELECT code FROM coordinate_operation_view WHERE table_name != 'concatenated_operation' AND " | Gen.iso19111.factory.ObjectType.ConcatenatedOperation => "SELECT code FROM concatenated_operation WHERE " | Gen.iso19111.factory.ObjectType.DatumEnsemble => "SELECT code FROM object_view WHERE table_name IN ('geodetic_datum', 'vertical_datum') AND type = 'ensemble' AND "

structure OfficialName where
  name : String
  table_name : String
  auth_name : String
  code : String
deriving Inhabited, Repr, DecidableEq

structure OperationRow (α : Type) where
  source : (String × String)
  target : (String × String)
  auth : String
  code : String
  table : String
  bbox : (Option (Gen.iso19111.model.BoundingBox α))
  area : α
  accuracy_missing : Bool
  accuracy : α
  replacement : (Option (String × String))
  replacement_is_unknown_grid : Bool
deriving Inhabited

inductive PointMotion where
  | Yes
  | No
deriving Inhabited, Repr, DecidableEq
def PointMotion.toIdx : PointMotion → Int
  | .Yes => 0
  | .No => 1

inductive RegistrySearch where
  | Forward
  | ForwardWithoutSuperseded
  | Both
  | BothKeepingSuperseded
  | IntoTarget
  | IntoTargetKeepingSuperseded
deriving Inhabited, Repr, DecidableEq
def RegistrySearch.toIdx : RegistrySearch → Int
  | .Forward => 0
  | .ForwardWithoutSuperseded => 1
  | .Both => 2
  | .BothKeepingSuperseded => 3
  | .IntoTarget => 4
  | .IntoTargetKeepingSuperseded => 5

inductive RegistryUse where
  | Database
  | None
deriving Inhabited, Repr, DecidableEq
def RegistryUse.toIdx : RegistryUse → Int
  | .Database => 0
  | .None => 1

structure SortExtents (α : Type) where
  area : (Option (Gen.iso19111.model.ObjectDomain α))
  source : (Option (Gen.iso19111.model.ObjectDomain α))
  target : (Option (Gen.iso19111.model.ObjectDomain α))
deriving Inhabited

inductive SpatialCriterion where
  | StrictContainment
  | PartialIntersection
deriving Inhabited, Repr, DecidableEq
def SpatialCriterion.toIdx : SpatialCriterion → Int
  | .StrictContainment => 0
  | .PartialIntersection => 1

inductive SupersededOperations where
  | Keep
  | Discard
deriving Inhabited, Repr, DecidableEq
def SupersededOperations.toIdx : SupersededOperations → Int
  | .Keep => 0
  | .Discard => 1

structure UnitInfo (α : Type) where
  authority : String
  code : String
  name : String
  category : String
  conv_factor : α
  proj_short_name : String
  deprecated : Bool
deriving Inhabited

def UnitInfo.beq {α : Type} [Num α] (a b : (Gen.iso19111.factory.UnitInfo α)) : Bool :=
  (decide (a.authority = b.authority)) && (decide (a.code = b.code)) && (decide (a.name = b.name)) && (decide (a.category = b.category)) && (decide (Num.eq a.conv_factor b.conv_factor)) && (decide (a.proj_short_name = b.proj_short_name)) && (decide (a.deprecated = b.deprecated))

def accuracy_of {α : Type} [Num α] (cell : (Gen.iso19111.factory.Cell α)) : (Option α) := do
  if (Gen.iso19111.factory.Cell.empty (α := α) cell) = true then
    return (← none)
  let t'1 ← (Gen.iso19111.factory.Cell.f64 (α := α) cell).toOption
  let value := t'1
  if Num.eq value (999.0 : α) then
    none
  else
    some value

def optional_text {α : Type} [Num α] (text : String) : (Option String) :=
  if text.isEmpty = true then none else (some text)

def accuracy_text {α : Type} [Num α] (cell : (Gen.iso19111.factory.Cell α)) : (Option String) :=
  match cell with | Gen.iso19111.factory.Cell.Real value => (let text := "{value}"; some (if ((Num.isFinite value) = true) ∧ (¬ ((Rs.contains text (Rs.pChar '.')) = true)) then (text ++ ".0") else text)) | other => (Gen.iso19111.factory.optional_text (α := α)) (Gen.iso19111.factory.Cell.text (α := α) other)

def add_type_crs_if_needed {α : Type} [Num α] (text : String) : String :=
  (let proj_text := #["proj=", "+proj=", "+init=", "+title="].any (fun (prefix' : String) => Rs.startsWith text (Rs.pStr prefix')); if (proj_text = true) ∧ (¬ ((Rs.contains text (Rs.pStr "type=crs")) = true)) then (text ++ " +type=crs") else text)

def angular_unit {α : Type} [Num α] (name : (Option String)) (factor : α) : (Gen.iso19111.model.UnitOfMeasure α) :=
  match name with | .none => Gen.iso19111.model.UnitOfMeasure.degree (α := α) | .some name => Gen.iso19111.model.UnitOfMeasure.degree (α := α) | .some name => Gen.iso19111.model.UnitOfMeasure.grad (α := α) | .some name => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor Gen.iso19111.model.UnitKind.Angular

def is_ignored_search_char {α : Type} [Num α] (ch : Char) : Bool :=
  (match ch with | ' ' | '_' | '-' | '/' | '(' | ')' | '.' | '&' | ',' => true | _ => false)

def canonical_search_name {α : Type} [Num α] (name : String) : String := Id.run do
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

def approximate_name {α : Type} [Num α] (candidate : String) (searched : String) (canonical_searched : String) : Bool :=
  (Rs.contains (Rs.lower candidate) (Rs.pStr (Rs.lower searched))) || (Rs.contains ((Gen.iso19111.factory.canonical_search_name (α := α)) candidate) (Rs.pStr canonical_searched))

def authority_restricts {α : Type} [Num α] (name : String) : Bool :=
  (!name.isEmpty) && (decide (name ≠ "any"))

def meridian_degrees {α : Type} [Num α] (text : String) : (Option α) := Id.run do
  let text := Rs.trim text
  match Rs.stripSuffix text (Rs.pStr "°W") with
  | .some prefix' =>
    return Option.map (fun (value : α) => -value) (Rs.parseF (Rs.trim prefix') : Except Unit α).toOption
  | _ =>
    pure ()
  match Rs.stripSuffix text (Rs.pStr "°E") with
  | .some prefix' =>
    return (Rs.parseF (Rs.trim prefix') : Except Unit α).toOption
  | _ =>
    pure ()
  return none

def axis_direction {α : Type} [Num α] (orientation : String) : (Except String (String × (Option α))) := do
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
  | .some rest =>
    return ("north", (Gen.iso19111.factory.meridian_degrees (α := α)) rest)
  | _ =>
    pure ()
  match Rs.stripPrefix orientation (Rs.pStr "South along ") with
  | .some rest =>
    return ("south", (Gen.iso19111.factory.meridian_degrees (α := α)) rest)
  | _ =>
    pure ()
  throw ("unknown axis direction: " ++ orientation)

def canonical_authority {α : Type} [Num α] (name : String) : String := Id.run do
  for known in #["EPSG", "ESRI", "PROJ"] do
    if (Rs.eqIgnoreCase name known) = true then
      return known
  return name

def domain_from_extent {α : Type} [Num α] (description : String) (south : (Gen.iso19111.factory.Cell α)) (north : (Gen.iso19111.factory.Cell α)) (west : (Gen.iso19111.factory.Cell α)) (east : (Gen.iso19111.factory.Cell α)) (scope : (Option String)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ObjectDomain α)) := do
  let mut t'1 : ((Option α) × (Option α) × (Option α) × (Option α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) south) = true then
    t'1 := (none, none, none, none)
  else
    let t'2 ← Gen.iso19111.factory.Cell.f64 (α := α) south
    let t'3 ← Gen.iso19111.factory.Cell.f64 (α := α) west
    let t'4 ← Gen.iso19111.factory.Cell.f64 (α := α) north
    let t'5 ← Gen.iso19111.factory.Cell.f64 (α := α) east
    t'1 := (some t'2, some t'3, some t'4, some t'5)
  let bbox := t'1
  return ({ scope := Option.map (fun (x__ : String) => x__) (scope.filter (fun (text : String) => !text.isEmpty)), area := if description.isEmpty = true then none else (some description), south := bbox.1, west := bbox.2.1, north := bbox.2.2.1, east := bbox.2.2.2, vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

def epsg_code_of_parameter {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Int :=
  if (Gen.iso19111.model.Parameter.code_space' (α := α) parameter) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.Parameter.code' (α := α) parameter)).toOption.getD (0 : Int)) else (0 : Int)

def escape_like {α : Type} [Num α] (text : String) : String :=
  Rs.replace (Rs.replace (Rs.replace text (Rs.pChar '\\') "\\\\") (Rs.pChar '_') "\\_") (Rs.pChar '%') "\\%"

def extent_contains {α : Type} [Num α] (extent : (Gen.iso19111.model.ObjectDomain α)) (other : (Gen.iso19111.model.ObjectDomain α)) : Bool :=
  match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) other) with | (.some left, .some right) => Gen.iso19111.model.BoundingBox.contains (α := α) left right | _ => true

def extent_intersects {α : Type} [Num α] (extent : (Gen.iso19111.model.ObjectDomain α)) (other : (Gen.iso19111.model.ObjectDomain α)) : Bool :=
  match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) other) with | (.some left, .some right) => Gen.iso19111.model.BoundingBox.intersects (α := α) left right | _ => true

def extent_of {α : Type} [Num α] (domain : (Gen.iso19111.model.ObjectDomain α)) : (Gen.iso19111.model.ObjectDomain α) :=
  ({ domain with scope := none } : (Gen.iso19111.model.ObjectDomain α))

def extent_pseudo_area {α : Type} [Num α] (extent : (Gen.iso19111.model.ObjectDomain α)) : α :=
  (Option.map (fun (bbox : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.pseudo_area (α := α) bbox) (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent)).getD (0.0 : α)

def genuine_table {α : Type} [Num α] (table : String) : String :=
  if (table = "geographic_2D_crs") ∨ (table = "geographic_3D_crs") then "geodetic_crs" else table

def helmert_parameter {α : Type} [Num α] (name : String) (code : String) (value : (Gen.iso19111.factory.Cell α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Parameter α)) := do
  let mut t'1 : α := default
  if (Gen.iso19111.factory.Cell.empty (α := α) value) = true then
    t'1 := (0.0 : α)
  else
    let t'2 ← Gen.iso19111.factory.Cell.f64 (α := α) value
    t'1 := t'2
  return ({ name := name, code_space := "EPSG", code := code, value := Gen.iso19111.model.ParameterValue.Measure ({ value := t'1, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Parameter α))

def intersect_extents {α : Type} [Num α] (sofar : (Gen.iso19111.model.ObjectDomain α)) (part : (Gen.iso19111.model.ObjectDomain α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := do
  match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) sofar, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) part) with
  | (.some left, .some right) =>
    if (Gen.iso19111.model.BoundingBox.contains (α := α) left right) = true then
      return (← some part)
    if (Gen.iso19111.model.BoundingBox.contains (α := α) right left) = true then
      return (← some sofar)
    let t'1 ← Gen.iso19111.model.BoundingBox.extent_intersection (α := α) left right
    some ((Gen.iso19111.model.ObjectDomain.from_bounding_box (α := α)) t'1)
  | _ =>
    some sofar

def layout_from_rows {α : Type} [Num α] (rows : (Array (String × String))) (path : String) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.Layout) := do
  if (Int.ofNat rows.size) ≠ (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Sql (path ++ " lacks DATABASE.LAYOUT.VERSION.MAJOR / DATABASE.LAYOUT.VERSION.MINOR metadata. It comes from another PROJ installation."))
  let mut major := (0 : Int)
  let mut minor := (0 : Int)
  for (key, value) in rows do
    let number := (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Rs.trim value)).toOption.getD (0 : Int)
    if key = "DATABASE.LAYOUT.VERSION.MAJOR" then
      major := number
    else
      minor := number
  if major ≠ (Gen.iso19111.factory.LAYOUT_MAJOR (α := α) : Int) then
    throw (Gen.iso19111.model.FactoryError.Sql (path ++ " contains DATABASE.LAYOUT.VERSION.MAJOR = " ++ (toString major) ++ " whereas " ++ (toString (Gen.iso19111.factory.LAYOUT_MAJOR (α := α) : Int)) ++ " is expected. It comes from another PROJ installation."))
  if minor < (Gen.iso19111.factory.LAYOUT_MINOR (α := α) : Int) then
    throw (Gen.iso19111.model.FactoryError.Sql (path ++ " contains DATABASE.LAYOUT.VERSION.MINOR = " ++ (toString minor) ++ " whereas a number >= " ++ (toString (Gen.iso19111.factory.LAYOUT_MINOR (α := α) : Int)) ++ " is expected. It comes from another PROJ installation."))
  return ({ major := major, minor := minor } : Gen.iso19111.factory.Layout)

def license_flag {α : Type} [Num α] (primary : (Gen.iso19111.factory.Cell α)) (fallback : (Gen.iso19111.factory.Cell α)) : Bool :=
  if (Gen.iso19111.factory.Cell.empty (α := α) primary) = true then (decide ((Gen.iso19111.factory.Cell.text (α := α) fallback) = "1")) else (decide ((Gen.iso19111.factory.Cell.text (α := α) primary) = "1"))

def linear_unit {α : Type} [Num α] (name : (Option String)) (factor : α) : (Gen.iso19111.model.UnitOfMeasure α) :=
  match name with | .none => Gen.iso19111.model.UnitOfMeasure.metre (α := α) | .some name => Gen.iso19111.model.UnitOfMeasure.metre (α := α) | .some name => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor Gen.iso19111.model.UnitKind.Linear

def name_filter_sql {α : Type} [Num α] (prefix' : String) (filter : String) : String :=
  match filter with | "" => "" | "ensemble" => "AND " ++ prefix' ++ "ensemble_accuracy IS NOT NULL " | "frame" => "AND " ++ prefix' ++ "frame_reference_epoch IS NOT NULL " | crs_type => "AND " ++ prefix' ++ "type = '" ++ crs_type ++ "' "

def normalize_measure {α : Type} [Num α] (unit_code : String) (value : String) : (Except Gen.iso19111.model.FactoryError (α × String)) := do
  if unit_code = "9110" then
    let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("sexagesimal value " ++ value ++ " is not numeric")) (Rs.parseF value : Except Unit α)
    let number := t'1
    let sign := if (Num.isSignNegative number) = true then (-1.0 : α) else (1.0 : α)
    let text := "{number:.12}"
    let digits := (Rs.getO (Rs.split text (Rs.pChar '.')) (1 : Int)).getD "000000000000"
    let minutes := (Rs.parseF ((Rs.getStr digits 0 (2 : Int)).getD "0") : Except Unit α).toOption.getD (0.0 : α)
    let seconds_digits := (Rs.getStr digits (2 : Int) (Rs.slen digits)).getD "0"
    let seconds := (Rs.parseF seconds_digits : Except Unit α).toOption.getD (0.0 : α)
    let scale := Num.powi (10.0 : α) ((if (-(2 ^ 31)) ≤ (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.slen seconds_digits) - (2 : Int)))) ∧ (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.slen seconds_digits) - (2 : Int)))) ≤ (2 ^ 31 - 1) then Except.ok (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.slen seconds_digits) - (2 : Int)))) else Except.error ()).toOption.getD (0 : Int))
    let degrees := ((Num.floor (Num.abs number)) + (minutes / (60.0 : α))) + ((seconds / scale) / (3600.0 : α))
    return (sign * degrees, "9102")
  let mut t'2 : α := default
  if value.isEmpty = true then
    t'2 := (0.0 : α)
  else
    let t'3 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("value " ++ value ++ " is not numeric")) (Rs.parseF value : Except Unit α)
    t'2 := t'3
  let number := t'2
  return (number, unit_code)

def object_name {α : Type} [Num α] (name : (Option String)) : (String × Bool) :=
  (let name := name.getD "unnamed"; match Rs.stripSuffix name (Rs.pStr " (deprecated)") with | .some stripped => (stripped, true) | .none => (name, false))

def projection_mapping {α : Type} [Num α] (method_code : Int) (name : String) : (Option Gen.iso19111.parammap.MethodMap) :=
  ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).find? (fun (mapping : Gen.iso19111.parammap.MethodMap) => ((decide (method_code ≠ (0 : Int))) && (decide (mapping.epsg_code = method_code))) || ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) mapping.wkt2_name name))

def pseudo_area {α : Type} [Num α] (south : (Gen.iso19111.factory.Cell α)) (west : (Gen.iso19111.factory.Cell α)) (north : (Gen.iso19111.factory.Cell α)) (east : (Gen.iso19111.factory.Cell α)) : α := Id.run do
  let .ok south := Gen.iso19111.factory.Cell.f64 (α := α) south
    | return (0.0 : α)
  let .ok west := Gen.iso19111.factory.Cell.f64 (α := α) west
    | return (0.0 : α)
  let .ok north := Gen.iso19111.factory.Cell.f64 (α := α) north
    | return (0.0 : α)
  let mut east := (Gen.iso19111.factory.Cell.f64 (α := α) east).toOption.getD west
  if east < west then
    east := east + (360.0 : α)
  let south_rad := south * (Gen.iso19111.factory.DEGREE_SI (α := α) : α)
  let north_rad := north * (Gen.iso19111.factory.DEGREE_SI (α := α) : α)
  return (east - west) * ((Num.sin north_rad) - (Num.sin south_rad))

def quote_identifier {α : Type} [Num α] (name : String) : String :=
  "\"" ++ (Rs.replace name (Rs.pChar '"') "\"\"") ++ "\""

def row_box {α : Type} [Num α] (south : (Gen.iso19111.factory.Cell α)) (west : (Gen.iso19111.factory.Cell α)) (north : (Gen.iso19111.factory.Cell α)) (east : (Gen.iso19111.factory.Cell α)) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← (Gen.iso19111.factory.Cell.f64 (α := α) west).toOption
  let t'2 ← (Gen.iso19111.factory.Cell.f64 (α := α) south).toOption
  let t'3 ← (Gen.iso19111.factory.Cell.f64 (α := α) east).toOption
  let t'4 ← (Gen.iso19111.factory.Cell.f64 (α := α) north).toOption
  some ((Gen.iso19111.model.BoundingBox.new (α := α)) t'1 t'2 t'3 t'4)

def same_unit {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) left) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) right))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ ((1.0e-15 : α) * (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right)))))

def wkt1_gdal_method_name {α : Type} [Num α] (method_code : Int) (name : String) : (Option String) := Id.run do
  if method_code = (Gen.iso19111.factory.EPSG_METHOD_POPULAR_VISUALISATION_PSEUDO_MERCATOR (α := α) : Int) then
    return some "Mercator_1SP"
  return ((Gen.iso19111.factory.projection_mapping (α := α)) method_code name).bind (fun (mapping : Gen.iso19111.parammap.MethodMap) => mapping.wkt1_name)

def world_extent {α : Type} [Num α] : (Gen.iso19111.model.ObjectDomain α) :=
  ({ scope := none, area := some "World", south := some (-90.0 : α), west := some (-180.0 : α), north := some (90.0 : α), east := some (180.0 : α), vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

end Gen.iso19111.factory

end ProjModel
