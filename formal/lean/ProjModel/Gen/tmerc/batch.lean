-- Written by formal/extract from src/tmerc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.coord
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.tmerc.batch.Forward (α : Type) where
  f0 : (Gen.tmerc.Tmerc α)
deriving Inhabited

@[nospecialize] def Gen.tmerc.batch.Forward.point {α : Type} [Num α] (self : (Gen.tmerc.batch.Forward α)) (lon_deg : α) (lat_deg : α) : (α × α) :=
  (Option.map (fun (xy : (Gen.coord.Projected α)) => (xy.east, xy.north)) (Gen.tmerc.Tmerc.forward (α := α) self.f0 lon_deg lat_deg).toOption).getD ((Num.nan : α), (Num.nan : α))

structure Gen.tmerc.batch.ForwardRad (α : Type) where
  f0 : (Gen.tmerc.Tmerc α)
deriving Inhabited

@[nospecialize] def Gen.tmerc.batch.ForwardRad.point {α : Type} [Num α] (self : (Gen.tmerc.batch.ForwardRad α)) (lon_rad : α) (lat_rad : α) : (α × α) :=
  (Option.map (fun (xy : (Gen.coord.Projected α)) => (xy.east, xy.north)) (Gen.tmerc.Tmerc.forward_rad (α := α) self.f0 lon_rad lat_rad).toOption).getD ((Num.nan : α), (Num.nan : α))

structure Gen.tmerc.batch.Inverse (α : Type) where
  f0 : (Gen.tmerc.Tmerc α)
deriving Inhabited

@[nospecialize] def Gen.tmerc.batch.Inverse.point {α : Type} [Num α] (self : (Gen.tmerc.batch.Inverse α)) (east : α) (north : α) : (α × α) :=
  (Option.map (fun (geo : (Gen.coord.Geographic α)) => (geo.lon_deg, geo.lat_deg)) (Gen.tmerc.Tmerc.inverse (α := α) self.f0 ({ east := east, north := north } : (Gen.coord.Projected α))).toOption).getD ((Num.nan : α), (Num.nan : α))

end ProjModel
