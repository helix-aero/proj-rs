-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.factory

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
  (match self with | Gen.iso19111.factory.Cell.Empty => true | _ => false) || (match self with | Gen.iso19111.factory.Cell.Text value => (value.isEmpty) | _ => false)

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

def angular_unit {α : Type} [Num α] (name : (Option String)) (factor : α) : (Gen.iso19111.model.UnitOfMeasure α) :=
  (let None := name; (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))

def authority_restricts {α : Type} [Num α] (name : String) : Bool :=
  (!(name.isEmpty)) && (decide (name ≠ "any"))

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

def is_ignored_search_char {α : Type} [Num α] (ch : Char) : Bool :=
  (match ch with | ' ' | '_' | '-' | '/' | '(' | ')' | '.' | '&' | ',' => true | _ => false)

def linear_unit {α : Type} [Num α] (name : (Option String)) (factor : α) : (Gen.iso19111.model.UnitOfMeasure α) :=
  (let None := name; (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))

def optional_text {α : Type} [Num α] (text : String) : (Option String) :=
  if (text.isEmpty) = true then none else (some text)

def quote_identifier {α : Type} [Num α] (name : String) : String :=
  "\"{}\""

def same_unit {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) left) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) right))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ ((1.0e-15 : α) * (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right)))))

def world_extent {α : Type} [Num α] : (Gen.iso19111.model.ObjectDomain α) :=
  ({ scope := none, area := some "World", south := some (-90.0 : α), west := some (-180.0 : α), north := some (90.0 : α), east := some (180.0 : α), vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

end Gen.iso19111.factory

end ProjModel
