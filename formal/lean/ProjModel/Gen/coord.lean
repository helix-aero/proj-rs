-- Written by formal/extract from src/coord.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.coord.Projected (α : Type) where
  east : α
  north : α
deriving Inhabited

structure Gen.coord.Geographic (α : Type) where
  lon_deg : α
  lat_deg : α
deriving Inhabited

@[nospecialize] def Gen.coord.Projected.is_finite {α : Type} [Num α] (self : (Gen.coord.Projected α)) : Bool :=
  (Num.isFinite self.east) && (Num.isFinite self.north)

@[nospecialize] def Gen.coord.Geographic.beq {α : Type} [Num α] (a b : (Gen.coord.Geographic α)) : Bool :=
  (decide (Num.eq a.lon_deg b.lon_deg)) && (decide (Num.eq a.lat_deg b.lat_deg))

@[nospecialize] def Gen.coord.Geographic.is_finite {α : Type} [Num α] (self : (Gen.coord.Geographic α)) : Bool :=
  (Num.isFinite self.lon_deg) && (Num.isFinite self.lat_deg)

@[nospecialize] def Gen.coord.Geographic.normalized {α : Type} [Num α] (self : (Gen.coord.Geographic α)) : (Gen.coord.Geographic α) :=
  ({ lon_deg := Rs.toDegrees ((Gen.angle.adjlon (α := α)) (Rs.toRadians self.lon_deg)), lat_deg := self.lat_deg } : (Gen.coord.Geographic α))

@[nospecialize] def Gen.coord.Projected.beq {α : Type} [Num α] (a b : (Gen.coord.Projected α)) : Bool :=
  (decide (Num.eq a.east b.east)) && (decide (Num.eq a.north b.north))

end ProjModel
