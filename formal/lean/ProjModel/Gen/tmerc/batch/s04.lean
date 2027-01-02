-- Written by formal/extract from src/tmerc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.s01
import ProjModel.Gen.tmerc.batch.s01
import ProjModel.Gen.tmerc.batch.vector.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc.batch.Forward.lanes {α : Type} [Num α] (self : (Gen.tmerc.batch.Forward α)) (tok : Gen.outside.PacketToken) (lon_deg : (Gen.outside.Packet α)) (lat_deg : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.tmerc.batch.vector.forward (α := α)) self.f0 tok lon_deg lat_deg

@[nospecialize] def Gen.tmerc.batch.Forward.toLanes {α : Type} [Num α] (self : (Gen.tmerc.batch.Forward α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.tmerc.batch.Forward.point (α := α) self, lanes := Gen.tmerc.batch.Forward.lanes (α := α) self }
  base

@[nospecialize] def Gen.tmerc.batch.ForwardRad.lanes {α : Type} [Num α] (self : (Gen.tmerc.batch.ForwardRad α)) (tok : Gen.outside.PacketToken) (lon_rad : (Gen.outside.Packet α)) (lat_rad : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.tmerc.batch.vector.forward_rad (α := α)) self.f0 tok lon_rad lat_rad

@[nospecialize] def Gen.tmerc.batch.ForwardRad.toLanes {α : Type} [Num α] (self : (Gen.tmerc.batch.ForwardRad α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.tmerc.batch.ForwardRad.point (α := α) self, lanes := Gen.tmerc.batch.ForwardRad.lanes (α := α) self }
  base

end ProjModel
