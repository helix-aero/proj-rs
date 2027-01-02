-- Written by formal/extract from src/tmerc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.outside.s04
import ProjModel.Gen.simd.kernels.s00
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.tmerc.batch.vector.s01
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc.batch.vector.inverse {α : Type} [Num α] (t : (Gen.tmerc.Tmerc α)) (tok : Gen.outside.PacketToken) (east : (Gen.outside.Packet α)) (north : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let x := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.sub (α := α) east (k t.x0)) (k t.ra)
  let y := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.sub (α := α) north (k t.y0)) (k t.ra)
  let mut cn := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.sub (α := α) y (k t.zb)) (k t.qn)
  let mut ce := Gen.outside.Packet.div (α := α) x (k t.qn)
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) x) (Gen.outside.Packet.is_finite (α := α) y)) (Gen.outside.Packet.le (α := α) (Gen.outside.Packet.abs (α := α) ce) (k (Gen.tmerc.CE_LIMIT (α := α) : α))))) = true) then
    return none
  let two_cn := Gen.outside.Packet.add (α := α) cn cn
  let (sin_arg_r, cos_arg_r) := Gen.outside.Packet.sin_cos (α := α) two_cn
  let exp_2_ce := Gen.outside.Packet.exp (α := α) (Gen.outside.Packet.add (α := α) ce ce)
  let half_inv := Gen.outside.Packet.div (α := α) (k (0.5 : α)) exp_2_ce
  let sinh_arg_i := Gen.outside.Packet.mul_add (α := α) (k (0.5 : α)) exp_2_ce (Gen.outside.Packet.neg (α := α) half_inv)
  let cosh_arg_i := Gen.outside.Packet.mul_add (α := α) (k (0.5 : α)) exp_2_ce half_inv
  let (d_cn, d_ce) := (Gen.tmerc.batch.vector.clenshaw_complex (α := α)) tok t.utg sin_arg_r cos_arg_r sinh_arg_i cosh_arg_i
  cn := Gen.outside.Packet.add (α := α) cn d_cn
  ce := Gen.outside.Packet.add (α := α) ce d_ce
  let (sin_cn, cos_cn) := Gen.outside.Packet.sin_cos (α := α) cn
  let sinh_ce := Gen.outside.Packet.sinh (α := α) ce
  ce := Gen.outside.Packet.atan2 (α := α) sinh_ce cos_cn
  let modulus := Gen.outside.Packet.hypot (α := α) sinh_ce cos_cn
  cn := Gen.outside.Packet.atan2 (α := α) sin_cn modulus
  let tmp := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) modulus) (Gen.outside.Packet.mul_add (α := α) sinh_ce sinh_ce (k (1.0 : α)))
  let sin_2_cn := Gen.outside.Packet.mul (α := α) sin_cn tmp
  let cos_2_cn := Gen.outside.Packet.mul_add (α := α) tmp modulus (k (-1.0 : α))
  let phi := (Gen.tmerc.batch.vector.gatg (α := α)) tok t.cgb cn cos_2_cn sin_2_cn
  let lon := (Gen.simd.kernels.adjlon (α := α)) tok (Gen.outside.Packet.add (α := α) ce (k t.lam0))
  return some (Gen.outside.Packet.mul (α := α) lon (k (Gen.simd.kernels.RAD_TO_DEG (α := α) : α)), Gen.outside.Packet.mul (α := α) phi (k (Gen.simd.kernels.RAD_TO_DEG (α := α) : α)))

end ProjModel
