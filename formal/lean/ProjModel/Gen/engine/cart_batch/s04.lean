-- Written by formal/extract from src/projections/cart_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.cart_batch.s00
import ProjModel.Gen.engine.cart_batch.s01
import ProjModel.Gen.engine.cart_batch.vector.s03
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.cart_batch.Forward.lanes {α : Type} [Num α] (self : (Gen.engine.cart_batch.Forward α)) (tok : Gen.outside.PacketToken) (lam : (Gen.outside.Packet α)) (phi : (Gen.outside.Packet α)) (height : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.engine.cart_batch.vector.forward (α := α)) self.f0 tok lam phi height

@[nospecialize] def Gen.engine.cart_batch.Forward.toLanes3 {α : Type} [Num α] (self : (Gen.engine.cart_batch.Forward α)) : (Gen.simd.Lanes3 α) :=
  let base : (Gen.simd.Lanes3 α) := { (default : (Gen.simd.Lanes3 α)) with point := Gen.engine.cart_batch.Forward.point (α := α) self, lanes := Gen.engine.cart_batch.Forward.lanes (α := α) self }
  base

@[nospecialize] def Gen.engine.cart_batch.Inverse.lanes {α : Type} [Num α] (self : (Gen.engine.cart_batch.Inverse α)) (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) (y : (Gen.outside.Packet α)) (z : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (Gen.engine.cart_batch.vector.inverse (α := α)) self.f0 tok x y z

@[nospecialize] def Gen.engine.cart_batch.Inverse.toLanes3 {α : Type} [Num α] (self : (Gen.engine.cart_batch.Inverse α)) : (Gen.simd.Lanes3 α) :=
  let base : (Gen.simd.Lanes3 α) := { (default : (Gen.simd.Lanes3 α)) with point := Gen.engine.cart_batch.Inverse.point (α := α) self, lanes := Gen.engine.cart_batch.Inverse.lanes (α := α) self }
  base

end ProjModel
