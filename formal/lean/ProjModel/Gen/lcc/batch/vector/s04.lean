-- Written by formal/extract from src/lcc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.simd.kernels.s00
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.lcc.batch.vector.forward {α : Type} [Num α] (l : (Gen.lcc.Lcc α)) (tok : Gen.outside.PacketToken) (lon_deg : (Gen.outside.Packet α)) (lat_deg : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let lon_r := Gen.outside.Packet.mul (α := α) lon_deg (k (Gen.simd.kernels.DEG_TO_RAD (α := α) : α))
  let lat_r := Gen.outside.Packet.mul (α := α) lat_deg (k (Gen.simd.kernels.DEG_TO_RAD (α := α) : α))
  let at_pole := Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) (Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.abs (α := α) lat_r) (k (Rs.fracPi2 : α)))) (k (Gen.lcc.EPS10 (α := α) : α))
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) ((Gen.simd.kernels.latitude_in_domain (α := α)) tok lat_r) (Gen.outside.Packet.is_finite (α := α) lon_r)) (Gen.outside.PacketMask.not (α := α) at_pole))) = true) then
    return none
  let phi := Gen.outside.Packet.min' (α := α) (Gen.outside.Packet.max' (α := α) lat_r (k (-(Rs.fracPi2 : α)))) (k (Rs.fracPi2 : α))
  let lam := (Gen.simd.kernels.adjlon (α := α)) tok (Gen.outside.Packet.sub (α := α) ((Gen.simd.kernels.adjlon (α := α)) tok lon_r) (k l.lam0))
  let (sin_phi, cos_phi) := Gen.outside.Packet.sin_cos (α := α) phi
  let ts := (Gen.simd.kernels.tsfn (α := α)) tok sin_phi cos_phi l.e
  let rho := Gen.outside.Packet.mul (α := α) (k l.c) (Gen.outside.Packet.exp (α := α) (Gen.outside.Packet.mul (α := α) (k l.n) (Gen.outside.Packet.log (α := α) ts)))
  let lam_n := Gen.outside.Packet.mul (α := α) lam (k l.n)
  let (sin_lam_n, cos_lam_n) := Gen.outside.Packet.sin_cos (α := α) lam_n
  let easting := Gen.outside.Packet.mul (α := α) (k l.k0) (Gen.outside.Packet.mul (α := α) rho sin_lam_n)
  let northing := Gen.outside.Packet.mul (α := α) (k l.k0) (Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) rho) cos_lam_n (k l.rho0))
  return some (Gen.outside.Packet.mul_add (α := α) (k l.a) easting (k l.x0), Gen.outside.Packet.mul_add (α := α) (k l.a) northing (k l.y0))

end ProjModel
