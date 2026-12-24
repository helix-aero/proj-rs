-- Written by formal/extract from src/merc/batch.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.coord
import ProjModel.Gen.merc

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.merc.batch

structure Forward (α : Type) where
  f0 : (Gen.merc.Mercator α)
deriving Inhabited

def Forward.point {α : Type} [Num α] (self : (Gen.merc.batch.Forward α)) (lon_deg : α) (lat_deg : α) : (α × α) :=
  (Option.map (fun (xy : (Gen.coord.Projected α)) => (xy.east, xy.north)) (Gen.merc.Mercator.forward (α := α) self.f0 lon_deg lat_deg).toOption).getD ((Num.nan : α), (Num.nan : α))

structure ForwardRad (α : Type) where
  f0 : (Gen.merc.Mercator α)
deriving Inhabited

def ForwardRad.point {α : Type} [Num α] (self : (Gen.merc.batch.ForwardRad α)) (lon_rad : α) (lat_rad : α) : (α × α) :=
  (Option.map (fun (xy : (Gen.coord.Projected α)) => (xy.east, xy.north)) (Gen.merc.Mercator.forward_rad (α := α) self.f0 lon_rad lat_rad).toOption).getD ((Num.nan : α), (Num.nan : α))

structure Inverse (α : Type) where
  f0 : (Gen.merc.Mercator α)
deriving Inhabited

def Inverse.point {α : Type} [Num α] (self : (Gen.merc.batch.Inverse α)) (east : α) (north : α) : (α × α) :=
  (Option.map (fun (geo : (Gen.coord.Geographic α)) => (geo.lon_deg, geo.lat_deg)) (Gen.merc.Mercator.inverse (α := α) self.f0 ({ east := east, north := north } : (Gen.coord.Projected α))).toOption).getD ((Num.nan : α), (Num.nan : α))

structure InverseUnit (α : Type) where
  f0 : (Gen.merc.Mercator α)
deriving Inhabited

def InverseUnit.point {α : Type} [Num α] (self : (Gen.merc.batch.InverseUnit α)) (x : α) (y : α) : (α × α) :=
  (Gen.merc.Mercator.inv_unit (α := α) self.f0 x y).toOption.getD ((Num.nan : α), (Num.nan : α))

end Gen.merc.batch

end ProjModel
