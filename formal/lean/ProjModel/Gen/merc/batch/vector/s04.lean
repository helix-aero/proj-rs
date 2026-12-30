-- Written by formal/extract from src/merc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.merc.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.simd.kernels.s00
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.merc.batch.vector.forward_rad {α : Type} [Num α] (m : (Gen.merc.Mercator α)) (tok : Gen.outside.PacketToken) (lon_r : (Gen.outside.Packet α)) (lat_r : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) ((Gen.simd.kernels.latitude_in_domain (α := α)) tok lat_r) (Gen.outside.Packet.is_finite (α := α) lon_r))) = true) then
    return none
  let phi := Gen.outside.Packet.min' (α := α) (Gen.outside.Packet.max' (α := α) lat_r (k (-(Rs.fracPi2 : α)))) (k (Rs.fracPi2 : α))
  let lam := (Gen.simd.kernels.adjlon (α := α)) tok (Gen.outside.Packet.sub (α := α) ((Gen.simd.kernels.adjlon (α := α)) tok lon_r) (k m.lam0))
  let y := match m.model with | Gen.merc.Model.Sphere => Gen.outside.Packet.asinh (α := α) (Gen.outside.Packet.tan (α := α) phi) | Gen.merc.Model.Ellipsoid e => (let (sin_phi, cos_phi) := Gen.outside.Packet.sin_cos (α := α) phi; Gen.outside.Packet.neg (α := α) (Gen.outside.Packet.log (α := α) ((Gen.simd.kernels.tsfn (α := α)) tok sin_phi cos_phi e)))
  let x := Gen.outside.Packet.mul (α := α) (k m.k0) lam
  let y'1 := Gen.outside.Packet.mul (α := α) (k m.k0) y
  let valid := Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) x) (Gen.outside.Packet.is_finite (α := α) y'1)
  let nan := k (Num.nan : α)
  return some ((Gen.outside.Packet.select (α := α)) valid (Gen.outside.Packet.mul_add (α := α) (k m.a) x (k m.x0)) nan, (Gen.outside.Packet.select (α := α)) valid (Gen.outside.Packet.mul_add (α := α) (k m.a) y'1 (k m.y0)) nan)

@[nospecialize] def Gen.merc.batch.vector.forward {α : Type} [Num α] (m : (Gen.merc.Mercator α)) (tok : Gen.outside.PacketToken) (lon_deg : (Gen.outside.Packet α)) (lat_deg : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value; (Gen.merc.batch.vector.forward_rad (α := α)) m tok (Gen.outside.Packet.mul (α := α) lon_deg (k (Gen.simd.kernels.DEG_TO_RAD (α := α) : α))) (Gen.outside.Packet.mul (α := α) lat_deg (k (Gen.simd.kernels.DEG_TO_RAD (α := α) : α))))

end ProjModel
