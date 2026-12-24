-- Written by formal/extract from src/coord.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.angle

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.coord

structure Geographic (α : Type) where
  lon_deg : α
  lat_deg : α
deriving Inhabited

def Geographic.is_finite {α : Type} [Num α] (self : (Gen.coord.Geographic α)) : Bool :=
  (Num.isFinite self.lon_deg) && (Num.isFinite self.lat_deg)

def Geographic.normalized {α : Type} [Num α] (self : (Gen.coord.Geographic α)) : (Gen.coord.Geographic α) :=
  ({ lon_deg := Rs.toDegrees ((Gen.angle.adjlon (α := α)) (Rs.toRadians self.lon_deg)), lat_deg := self.lat_deg } : (Gen.coord.Geographic α))

structure Projected (α : Type) where
  east : α
  north : α
deriving Inhabited

def Projected.is_finite {α : Type} [Num α] (self : (Gen.coord.Projected α)) : Bool :=
  (Num.isFinite self.east) && (Num.isFinite self.north)

end Gen.coord

end ProjModel
