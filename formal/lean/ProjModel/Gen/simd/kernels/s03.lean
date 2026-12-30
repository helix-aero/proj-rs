-- Written by formal/extract from src/simd/kernels.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.kernels.tsfn {α : Type} [Num α] (tok : Gen.outside.PacketToken) (sin_phi : (Gen.outside.Packet α)) (cos_phi : (Gen.outside.Packet α)) (e : α) : (Gen.outside.Packet α) :=
  (let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value; let one := k (1.0 : α); let positive := Gen.outside.Packet.div (α := α) cos_phi (Gen.outside.Packet.add (α := α) one sin_phi); let negative := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.sub (α := α) one sin_phi) cos_phi; let ratio := (Gen.outside.Packet.select (α := α)) (Gen.outside.Packet.gt (α := α) sin_phi ((Gen.outside.Packet.zero (α := α)) tok)) positive negative; Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.exp (α := α) (Gen.outside.Packet.mul (α := α) (k e) (Gen.outside.Packet.atanh (α := α) (Gen.outside.Packet.mul (α := α) (k e) sin_phi)))) ratio)

@[nospecialize] def Gen.simd.kernels.asin {α : Type} [Num α] (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let one := (Gen.outside.Packet.splat (α := α)) tok (1.0 : α); Gen.outside.Packet.atan2 (α := α) x (Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.sub (α := α) one x) (Gen.outside.Packet.add (α := α) one x))))

end ProjModel
