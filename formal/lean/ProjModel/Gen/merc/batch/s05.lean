-- Written by formal/extract from src/merc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.merc.batch.s01
import ProjModel.Gen.merc.batch.vector.s04
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.merc.batch.Forward.lanes {α : Type} [Num α] (self : (Gen.merc.batch.Forward α)) (tok : Gen.outside.PacketToken) (lon_deg : (Gen.outside.Packet α)) (lat_deg : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.merc.batch.vector.forward (α := α)) self.f0 tok lon_deg lat_deg

@[nospecialize] def Gen.merc.batch.Forward.toLanes {α : Type} [Num α] (self : (Gen.merc.batch.Forward α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.merc.batch.Forward.point (α := α) self, lanes := Gen.merc.batch.Forward.lanes (α := α) self }
  base

@[nospecialize] def Gen.merc.batch.ForwardRad.lanes {α : Type} [Num α] (self : (Gen.merc.batch.ForwardRad α)) (tok : Gen.outside.PacketToken) (lon_rad : (Gen.outside.Packet α)) (lat_rad : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.merc.batch.vector.forward_rad (α := α)) self.f0 tok lon_rad lat_rad

@[nospecialize] def Gen.merc.batch.ForwardRad.toLanes {α : Type} [Num α] (self : (Gen.merc.batch.ForwardRad α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.merc.batch.ForwardRad.point (α := α) self, lanes := Gen.merc.batch.ForwardRad.lanes (α := α) self }
  base

end ProjModel
