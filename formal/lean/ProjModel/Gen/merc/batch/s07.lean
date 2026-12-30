-- Written by formal/extract from src/merc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.merc.batch.s01
import ProjModel.Gen.merc.batch.vector.s06
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.merc.batch.Inverse.lanes {α : Type} [Num α] (self : (Gen.merc.batch.Inverse α)) (tok : Gen.outside.PacketToken) (east : (Gen.outside.Packet α)) (north : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.merc.batch.vector.inverse (α := α)) self.f0 tok east north

@[nospecialize] def Gen.merc.batch.Inverse.toLanes {α : Type} [Num α] (self : (Gen.merc.batch.Inverse α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.merc.batch.Inverse.point (α := α) self, lanes := Gen.merc.batch.Inverse.lanes (α := α) self }
  base

@[nospecialize] def Gen.merc.batch.InverseUnit.lanes {α : Type} [Num α] (self : (Gen.merc.batch.InverseUnit α)) (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) (y : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.merc.batch.vector.inverse_unit (α := α)) self.f0 tok x y

@[nospecialize] def Gen.merc.batch.InverseUnit.toLanes {α : Type} [Num α] (self : (Gen.merc.batch.InverseUnit α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.merc.batch.InverseUnit.point (α := α) self, lanes := Gen.merc.batch.InverseUnit.lanes (α := α) self }
  base

end ProjModel
