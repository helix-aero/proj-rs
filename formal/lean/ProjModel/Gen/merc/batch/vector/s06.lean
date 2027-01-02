-- Written by formal/extract from src/merc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.merc.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.outside.s04
import ProjModel.Gen.simd.kernels.s00
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.merc.batch.vector.inverse_unit {α : Type} [Num α] (m : (Gen.merc.Mercator α)) (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) (y : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) x) (Gen.outside.Packet.is_finite (α := α) y))) = true) then
    return none
  let lam := Gen.outside.Packet.div (α := α) x (k m.k0)
  let scaled := Gen.outside.Packet.div (α := α) y (k m.k0)
  let phi := match m.model with | Gen.merc.Model.Sphere => Gen.outside.Packet.atan (α := α) (Gen.outside.Packet.sinh (α := α) scaled) | Gen.merc.Model.Ellipsoid e => (Gen.simd.kernels.phi2 (α := α)) tok (Gen.outside.Packet.exp (α := α) (Gen.outside.Packet.neg (α := α) scaled)) e
  return some (lam, phi)

@[nospecialize] def Gen.merc.batch.vector.inverse {α : Type} [Num α] (m : (Gen.merc.Mercator α)) (tok : Gen.outside.PacketToken) (east : (Gen.outside.Packet α)) (north : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let (x, y) := (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.sub (α := α) east (k m.x0)) (k m.a), Gen.outside.Packet.div (α := α) (Gen.outside.Packet.sub (α := α) north (k m.y0)) (k m.a))
  let t'1 ← (Gen.merc.batch.vector.inverse_unit (α := α)) m tok x y
  let (lam, phi) := t'1
  let lon := (Gen.simd.kernels.adjlon (α := α)) tok (Gen.outside.Packet.add (α := α) lam (k m.lam0))
  some (Gen.outside.Packet.mul (α := α) lon (k (Gen.simd.kernels.RAD_TO_DEG (α := α) : α)), Gen.outside.Packet.mul (α := α) phi (k (Gen.simd.kernels.RAD_TO_DEG (α := α) : α)))

end ProjModel
