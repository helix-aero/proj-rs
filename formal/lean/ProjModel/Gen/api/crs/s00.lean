-- Written by formal/extract from src/api/crs.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.api.crs.BBox (α : Type) where
  west : α
  south : α
  east : α
  north : α
deriving Inhabited

@[nospecialize] def Gen.api.crs.BBox.new {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Gen.api.crs.BBox α) :=
  ({ west := west, south := south, east := east, north := north } : (Gen.api.crs.BBox α))

@[nospecialize] def Gen.api.crs.BBox.beq {α : Type} [Num α] (a b : (Gen.api.crs.BBox α)) : Bool :=
  (decide (Num.eq a.west b.west)) && (decide (Num.eq a.south b.south)) && (decide (Num.eq a.east b.east)) && (decide (Num.eq a.north b.north))

inductive Gen.api.crs.CrsKind where
  | Geographic
  | Geocentric
  | Projected
  | Vertical
  | Compound
  | Bound
  | Engineering
  | Other
deriving Inhabited, Repr, DecidableEq
def Gen.api.crs.CrsKind.toIdx : Gen.api.crs.CrsKind → Int
  | .Geographic => 0
  | .Geocentric => 1
  | .Projected => 2
  | .Vertical => 3
  | .Compound => 4
  | .Bound => 5
  | .Engineering => 6
  | .Other => 7

inductive Gen.api.crs.WktVersion where
  | Wkt2015
  | Wkt2015Simplified
  | Wkt2019
  | Wkt2019Simplified
  | Wkt1Gdal
  | Wkt1Esri
deriving Repr, DecidableEq
instance : Inhabited Gen.api.crs.WktVersion := ⟨.Wkt2019⟩
def Gen.api.crs.WktVersion.toIdx : Gen.api.crs.WktVersion → Int
  | .Wkt2015 => 0
  | .Wkt2015Simplified => 1
  | .Wkt2019 => 2
  | .Wkt2019Simplified => 3
  | .Wkt1Gdal => 4
  | .Wkt1Esri => 5

end ProjModel
