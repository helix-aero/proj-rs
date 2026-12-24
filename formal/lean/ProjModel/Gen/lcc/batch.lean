-- Written by formal/extract from src/lcc/batch.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.coord
import ProjModel.Gen.lcc

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.lcc.batch

structure Forward (α : Type) where
  f0 : (Gen.lcc.Lcc α)
deriving Inhabited

def Forward.point {α : Type} [Num α] (self : (Gen.lcc.batch.Forward α)) (lon_deg : α) (lat_deg : α) : (α × α) :=
  (Option.map (fun (xy : (Gen.coord.Projected α)) => (xy.east, xy.north)) (Gen.lcc.Lcc.forward (α := α) self.f0 lon_deg lat_deg).toOption).getD ((Num.nan : α), (Num.nan : α))

structure Inverse (α : Type) where
  f0 : (Gen.lcc.Lcc α)
deriving Inhabited

def Inverse.point {α : Type} [Num α] (self : (Gen.lcc.batch.Inverse α)) (east : α) (north : α) : (α × α) :=
  (Option.map (fun (geo : (Gen.coord.Geographic α)) => (geo.lon_deg, geo.lat_deg)) (Gen.lcc.Lcc.inverse (α := α) self.f0 ({ east := east, north := north } : (Gen.coord.Projected α))).toOption).getD ((Num.nan : α), (Num.nan : α))

end Gen.lcc.batch

end ProjModel
