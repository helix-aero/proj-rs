-- Written by formal/extract from src/lcc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.lcc.batch.s01
import ProjModel.Gen.lcc.batch.vector.s06
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.lcc.batch.Inverse.lanes {α : Type} [Num α] (self : (Gen.lcc.batch.Inverse α)) (tok : Gen.outside.PacketToken) (east : (Gen.outside.Packet α)) (north : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.lcc.batch.vector.inverse (α := α)) self.f0 tok east north

@[nospecialize] def Gen.lcc.batch.Inverse.toLanes {α : Type} [Num α] (self : (Gen.lcc.batch.Inverse α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.lcc.batch.Inverse.point (α := α) self, lanes := Gen.lcc.batch.Inverse.lanes (α := α) self }
  base

end ProjModel
