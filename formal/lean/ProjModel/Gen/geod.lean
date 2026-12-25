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

@[noinline, nospecialize] def Gen.geod.Geod.fmt.hit {α : Type} [Num α] (a0 : (Gen.geod.Geod α)) (a1 : String) : (Except Unit String) :=
  dbgTrace "opaque geod::Geod::fmt" fun _ => default
@[implemented_by Gen.geod.Geod.fmt.hit] opaque Gen.geod.Geod.fmt {α : Type} [Num α] (a0 : (Gen.geod.Geod α)) (a1 : String) : (Except Unit String)

structure Gen.geod.Inverse (α : Type) where
  distance : α
  azimuth1 : α
  azimuth2 : α
deriving Inhabited

@[nospecialize] def Gen.geod.Geod.inverse {α : Type} [Num α] (self : (Gen.geod.Geod α)) (lat1 : α) (lon1 : α) (lat2 : α) (lon2 : α) : (Gen.geod.Inverse α) :=
  (let (distance, azimuth1, azimuth2) := Gen.geodesic.Geodesic.inverse_full (α := α) self.earth lat1 lon1 lat2 lon2; ({ distance := distance, azimuth1 := azimuth1, azimuth2 := azimuth2 } : (Gen.geod.Inverse α)))

structure Gen.geod.Line (α : Type) where
  line : (Gen.geodesic.GeodesicLine α)
deriving Inhabited

@[nospecialize] def Gen.geod.Geod.line {α : Type} [Num α] (self : (Gen.geod.Geod α)) (lat1 : α) (lon1 : α) (azimuth1 : α) : (Gen.geod.Line α) :=
  ({ line := (Gen.geodesic.GeodesicLine.plain (α := α)) self.earth lat1 lon1 azimuth1 } : (Gen.geod.Line α))

@[nospecialize] def Gen.geod.Geod.new {α : Type} [Num α] (a : α) (f : α) : (Gen.geod.Geod α) :=
  ({ earth := (Gen.geodesic.Geodesic.new (α := α)) a f } : (Gen.geod.Geod α))

@[nospecialize] def Gen.geod.Inverse.beq {α : Type} [Num α] (a b : (Gen.geod.Inverse α)) : Bool :=
  (decide (Num.eq a.distance b.distance)) && (decide (Num.eq a.azimuth1 b.azimuth1)) && (decide (Num.eq a.azimuth2 b.azimuth2))

@[noinline, nospecialize] def Gen.geod.Line.fmt.hit {α : Type} [Num α] (a0 : (Gen.geod.Line α)) (a1 : String) : (Except Unit String) :=
  dbgTrace "opaque geod::Line::fmt" fun _ => default
@[implemented_by Gen.geod.Line.fmt.hit] opaque Gen.geod.Line.fmt {α : Type} [Num α] (a0 : (Gen.geod.Line α)) (a1 : String) : (Except Unit String)

@[nospecialize] def Gen.geod.Line.position {α : Type} [Num α] (self : (Gen.geod.Line α)) (distance : α) : (α × α × α) :=
  Gen.geodesic.GeodesicLine.position_azimuth (α := α) self.line distance

end ProjModel
