-- Written by formal/extract from src/geod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.geodesic.s00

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

@[nospecialize] def Gen.geod.Line.position {α : Type} [Num α] (self : (Gen.geod.Line α)) (distance : α) : (α × α × α) :=
  Gen.geodesic.GeodesicLine.position_azimuth (α := α) self.line distance

structure Gen.geod.Inverse (α : Type) where
  distance : α
  azimuth1 : α
  azimuth2 : α
deriving Inhabited

@[nospecialize] def Gen.geod.Geod.inverse {α : Type} [Num α] (self : (Gen.geod.Geod α)) (lat1 : α) (lon1 : α) (lat2 : α) (lon2 : α) : (Gen.geod.Inverse α) :=
  (let (distance, azimuth1, azimuth2) := Gen.geodesic.Geodesic.inverse_full (α := α) self.earth lat1 lon1 lat2 lon2; ({ distance := distance, azimuth1 := azimuth1, azimuth2 := azimuth2 } : (Gen.geod.Inverse α)))

@[nospecialize] def Gen.geod.Geod.line {α : Type} [Num α] (self : (Gen.geod.Geod α)) (lat1 : α) (lon1 : α) (azimuth1 : α) : (Gen.geod.Line α) :=
  ({ line := (Gen.geodesic.GeodesicLine.plain (α := α)) self.earth lat1 lon1 azimuth1 } : (Gen.geod.Line α))

@[nospecialize] def Gen.geod.Geod.new {α : Type} [Num α] (a : α) (f : α) : (Gen.geod.Geod α) :=
  ({ earth := (Gen.geodesic.Geodesic.new (α := α)) a f } : (Gen.geod.Geod α))

@[nospecialize] def Gen.geod.Geod.fmt {α : Type} [Num α] (self : (Gen.geod.Geod α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "Geod { .. }"
  .ok ()
  return f

@[nospecialize] def Gen.geod.Inverse.beq {α : Type} [Num α] (a b : (Gen.geod.Inverse α)) : Bool :=
  (decide (Num.eq a.distance b.distance)) && (decide (Num.eq a.azimuth1 b.azimuth1)) && (decide (Num.eq a.azimuth2 b.azimuth2))

@[nospecialize] def Gen.geod.Line.fmt {α : Type} [Num α] (self : (Gen.geod.Line α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "Line { .. }"
  .ok ()
  return f

end ProjModel
