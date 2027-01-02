-- Written by formal/extract from src/lcc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.lcc.batch.s01
import ProjModel.Gen.lcc.batch.vector.s04
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.lcc.batch.Forward.lanes {α : Type} [Num α] (self : (Gen.lcc.batch.Forward α)) (tok : Gen.outside.PacketToken) (lon_deg : (Gen.outside.Packet α)) (lat_deg : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.lcc.batch.vector.forward (α := α)) self.f0 tok lon_deg lat_deg

@[nospecialize] def Gen.lcc.batch.Forward.toLanes {α : Type} [Num α] (self : (Gen.lcc.batch.Forward α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.lcc.batch.Forward.point (α := α) self, lanes := Gen.lcc.batch.Forward.lanes (α := α) self }
  base

end ProjModel
