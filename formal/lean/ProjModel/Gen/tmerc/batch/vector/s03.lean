-- Written by formal/extract from src/tmerc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.simd.kernels.s00
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.tmerc.batch.vector.s01
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc.batch.vector.forward_rad {α : Type} [Num α] (t : (Gen.tmerc.Tmerc α)) (tok : Gen.outside.PacketToken) (lon_r : (Gen.outside.Packet α)) (lat_r : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) ((Gen.simd.kernels.latitude_in_domain (α := α)) tok lat_r) (Gen.outside.Packet.is_finite (α := α) lon_r))) = true) then
    return none
  let phi := Gen.outside.Packet.min' (α := α) (Gen.outside.Packet.max' (α := α) lat_r (k (-(Rs.fracPi2 : α)))) (k (Rs.fracPi2 : α))
  let lam := (Gen.simd.kernels.adjlon (α := α)) tok (Gen.outside.Packet.sub (α := α) ((Gen.simd.kernels.adjlon (α := α)) tok lon_r) (k t.lam0))
  let two_phi := Gen.outside.Packet.add (α := α) phi phi
  let (sin_2phi, cos_2phi) := Gen.outside.Packet.sin_cos (α := α) two_phi
  let mut cn := (Gen.tmerc.batch.vector.gatg (α := α)) tok t.cbg phi cos_2phi sin_2phi
  let (sin_cn, cos_cn) := Gen.outside.Packet.sin_cos (α := α) cn
  let (sin_ce, cos_ce) := Gen.outside.Packet.sin_cos (α := α) lam
  let cos_cn_cos_ce := Gen.outside.Packet.mul (α := α) cos_cn cos_ce
  cn := Gen.outside.Packet.atan2 (α := α) sin_cn cos_cn_cos_ce
  let inv_denom := Gen.outside.Packet.div (α := α) (k (1.0 : α)) (Gen.outside.Packet.hypot (α := α) sin_cn cos_cn_cos_ce)
  let tan_ce := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) sin_ce cos_cn) inv_denom
  let mut ce := Gen.outside.Packet.asinh (α := α) tan_ce
  let two_inv := Gen.outside.Packet.mul (α := α) (k (2.0 : α)) inv_denom
  let two_inv_sq := Gen.outside.Packet.mul (α := α) two_inv inv_denom
  let tmp_r := Gen.outside.Packet.mul (α := α) cos_cn_cos_ce two_inv_sq
  let sin_arg_r := Gen.outside.Packet.mul (α := α) sin_cn tmp_r
  let cos_arg_r := Gen.outside.Packet.mul_add (α := α) cos_cn_cos_ce tmp_r (k (-1.0 : α))
  let sinh_arg_i := Gen.outside.Packet.mul (α := α) tan_ce two_inv
  let cosh_arg_i := Gen.outside.Packet.sub (α := α) two_inv_sq (k (1.0 : α))
  let (d_cn, d_ce) := (Gen.tmerc.batch.vector.clenshaw_complex (α := α)) tok t.gtu sin_arg_r cos_arg_r sinh_arg_i cosh_arg_i
  cn := Gen.outside.Packet.add (α := α) cn d_cn
  ce := Gen.outside.Packet.add (α := α) ce d_ce
  let inside := Gen.outside.Packet.le (α := α) (Gen.outside.Packet.abs (α := α) ce) (k (Gen.tmerc.CE_LIMIT (α := α) : α))
  let east := Gen.outside.Packet.mul_add (α := α) (k t.a) (Gen.outside.Packet.mul (α := α) (k t.qn) ce) (k t.x0)
  let north := Gen.outside.Packet.mul_add (α := α) (k t.a) (Gen.outside.Packet.mul_add (α := α) (k t.qn) cn (k t.zb)) (k t.y0)
  let nan := k (Num.nan : α)
  return some ((Gen.outside.Packet.select (α := α)) inside east nan, (Gen.outside.Packet.select (α := α)) inside north nan)

@[nospecialize] def Gen.tmerc.batch.vector.forward {α : Type} [Num α] (t : (Gen.tmerc.Tmerc α)) (tok : Gen.outside.PacketToken) (lon_deg : (Gen.outside.Packet α)) (lat_deg : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value; (Gen.tmerc.batch.vector.forward_rad (α := α)) t tok (Gen.outside.Packet.mul (α := α) lon_deg (k (Gen.simd.kernels.DEG_TO_RAD (α := α) : α))) (Gen.outside.Packet.mul (α := α) lat_deg (k (Gen.simd.kernels.DEG_TO_RAD (α := α) : α))))

end ProjModel
