-- Written by formal/extract from src/projsync.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projsync

structure Bbox (α : Type) where
  west : α
  south : α
  east : α
  north : α
deriving Inhabited

def Bbox.new {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Gen.projsync.Bbox α) := Id.run do
  let (west, east) := (west, east)
  let mut west := west
  let mut east := east
  if (west > (180.0 : α)) ∧ (east > west) then
    west := west - (360.0 : α)
    east := east - (360.0 : α)
  else
    if (west < (-180.0 : α)) ∧ (east > west) then
      west := west + (360.0 : α)
      east := east + (360.0 : α)
    else
      if (((Num.abs west) < (180.0 : α)) ∧ ((Num.abs east) < (180.0 : α))) ∧ (east < west) then
        east := east + (360.0 : α)
  return ({ west := west, south := south, east := east, north := north } : (Gen.projsync.Bbox α))

structure DownloadError where
  url : String
deriving Inhabited, Repr, DecidableEq

def DownloadError.url' {α : Type} [Num α] (self : Gen.projsync.DownloadError) : String :=
  self.url

inductive Geometry (α : Type) where
  | Absent
  | Unusable
  | World (south : α) (north : α)
  | Bounds (west : α) (south : α) (east : α) (north : α)
deriving Inhabited

structure Entry (α : Type) where
  name : String
  source_id : (Option String)
  area_of_use : (Option String)
  file_size : Int
  version_added : (Option String)
  version_removed : (Option String)
  geometry : (Gen.projsync.Geometry α)
deriving Inhabited

def INDEX_FILE_NAME {α : Type} [Num α] : String :=
  "files.geojson"

structure Index (α : Type) where
  entries : (Array (Gen.projsync.Entry α))
deriving Inhabited

def Index.entries' {α : Type} [Num α] (self : (Gen.projsync.Index α)) : (Array (Gen.projsync.Entry α)) :=
  self.entries

structure IndexError where
  f0 : String
deriving Inhabited, Repr, DecidableEq

def MAX_DEPTH {α : Type} [Num α] : Int :=
  (128 : Int)

inductive SpatialTest where
  | Intersects
  | Contains
deriving Inhabited, Repr, DecidableEq
def SpatialTest.toIdx : SpatialTest → Int
  | .Intersects => 0
  | .Contains => 1

inductive VersionFiltering where
  | Apply
  | Ignore
deriving Inhabited, Repr, DecidableEq
def VersionFiltering.toIdx : VersionFiltering → Int
  | .Apply => 0
  | .Ignore => 1

inductive WorldCoverage where
  | Include
  | Exclude
deriving Inhabited, Repr, DecidableEq
def WorldCoverage.toIdx : WorldCoverage → Int
  | .Include => 0
  | .Exclude => 1

structure Query (α : Type) where
  source_id : String
  area_of_use : String
  file : String
  bbox : (Option (Gen.projsync.Bbox α))
  all : Bool
  spatial_test : Gen.projsync.SpatialTest
  world_coverage : Gen.projsync.WorldCoverage
  version_filtering : Gen.projsync.VersionFiltering
deriving Inhabited

structure Reader where
  bytes : (Array Int)
  text : String
  position : Int
deriving Inhabited, Repr, DecidableEq

def Reader.enter {α : Type} [Num α] (self : Gen.projsync.Reader) (depth : Int) : (Except String Unit) :=
  if depth ≥ (Gen.projsync.MAX_DEPTH (α := α) : Int) then (.error "Too deep nesting in JSON content") else (.ok ())

def Reader.error {α : Type} [Num α] (self : Gen.projsync.Reader) (what : String) : String :=
  "[json.exception.parse_error] at byte {}: {what}"

def Reader.peek {α : Type} [Num α] (self : Gen.projsync.Reader) : (Option Int) :=
  self.bytes[Int.toNat self.position]?

end Gen.projsync

end ProjModel
