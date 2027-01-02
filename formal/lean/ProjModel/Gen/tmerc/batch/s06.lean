-- Written by formal/extract from src/tmerc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.s01
import ProjModel.Gen.tmerc.batch.s01
import ProjModel.Gen.tmerc.batch.vector.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc.batch.Inverse.lanes {α : Type} [Num α] (self : (Gen.tmerc.batch.Inverse α)) (tok : Gen.outside.PacketToken) (east : (Gen.outside.Packet α)) (north : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.tmerc.batch.vector.inverse (α := α)) self.f0 tok east north

@[nospecialize] def Gen.tmerc.batch.Inverse.toLanes {α : Type} [Num α] (self : (Gen.tmerc.batch.Inverse α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.tmerc.batch.Inverse.point (α := α) self, lanes := Gen.tmerc.batch.Inverse.lanes (α := α) self }
  base

end ProjModel
