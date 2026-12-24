-- Written by formal/extract from src/geod.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.geodesic

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.geod.Geod (α : Type) where
  earth : (Gen.geodesic.Geodesic α)
deriving Inhabited

structure Gen.geod.Line (α : Type) where
  line : (Gen.geodesic.GeodesicLine α)
deriving Inhabited

def Gen.geod.Geod.line {α : Type} [Num α] (self : (Gen.geod.Geod α)) (lat1 : α) (lon1 : α) (azimuth1 : α) : (Gen.geod.Line α) :=
  ({ line := (Gen.geodesic.GeodesicLine.plain (α := α)) self.earth lat1 lon1 azimuth1 } : (Gen.geod.Line α))

def Gen.geod.Geod.new {α : Type} [Num α] (a : α) (f : α) : (Gen.geod.Geod α) :=
  ({ earth := (Gen.geodesic.Geodesic.new (α := α)) a f } : (Gen.geod.Geod α))

structure Gen.geod.Inverse (α : Type) where
  distance : α
  azimuth1 : α
  azimuth2 : α
deriving Inhabited

def Gen.geod.Inverse.beq {α : Type} [Num α] (a b : (Gen.geod.Inverse α)) : Bool :=
  (decide (Num.eq a.distance b.distance)) && (decide (Num.eq a.azimuth1 b.azimuth1)) && (decide (Num.eq a.azimuth2 b.azimuth2))

end ProjModel
