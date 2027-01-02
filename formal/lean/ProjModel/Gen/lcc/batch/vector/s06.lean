-- Written by formal/extract from src/lcc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.simd.kernels.s00
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.lcc.batch.vector.inverse {α : Type} [Num α] (l : (Gen.lcc.Lcc α)) (tok : Gen.outside.PacketToken) (east : (Gen.outside.Packet α)) (north : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let mut x := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.sub (α := α) east (k l.x0)) (k l.ra)) (k l.k0)
  let mut y := Gen.outside.Packet.sub (α := α) (k l.rho0) (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.sub (α := α) north (k l.y0)) (k l.ra)) (k l.k0))
  let mut rho := Gen.outside.Packet.hypot (α := α) x y
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) x) (Gen.outside.Packet.is_finite (α := α) y)) (Gen.outside.PacketMask.not (α := α) (Gen.outside.Packet.eq (α := α) rho ((Gen.outside.Packet.zero (α := α)) tok))))) = true) then
    return none
  if l.n < (0.0 : α) then
    rho := Gen.outside.Packet.neg (α := α) rho
    x := Gen.outside.Packet.neg (α := α) x
    y := Gen.outside.Packet.neg (α := α) y
  let ts := Gen.outside.Packet.powf (α := α) (Gen.outside.Packet.div (α := α) rho (k l.c)) (k ((1.0 : α) / l.n))
  let phi := (Gen.simd.kernels.phi2 (α := α)) tok ts l.e
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.Packet.is_finite (α := α) phi)) = true) then
    return none
  let lam := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.atan2 (α := α) x y) (k l.n)
  let lon := (Gen.simd.kernels.adjlon (α := α)) tok (Gen.outside.Packet.add (α := α) lam (k l.lam0))
  return some (Gen.outside.Packet.mul (α := α) lon (k (Gen.simd.kernels.RAD_TO_DEG (α := α) : α)), Gen.outside.Packet.mul (α := α) phi (k (Gen.simd.kernels.RAD_TO_DEG (α := α) : α)))

end ProjModel
