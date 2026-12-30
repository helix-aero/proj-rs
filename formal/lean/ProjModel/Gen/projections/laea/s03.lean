-- Written by formal/extract from src/projections/laea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.projections.laea.s00
import ProjModel.Gen.simd.kernels.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.laea.Laea.forward_lanes {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (tok : Gen.outside.PacketToken) (lam : (Gen.outside.Packet α)) (phi : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) ((Gen.simd.kernels.latitude_in_domain (α := α)) tok phi) (Gen.outside.Packet.is_finite (α := α) lam))) = true) then
    return none
  let (sin_phi, cos_phi) := Gen.outside.Packet.sin_cos (α := α) phi
  let xi := (Gen.simd.kernels.auxlat_convert (α := α)) tok phi sin_phi cos_phi self.fwd_coeffs
  let (sin_lam, cos_lam) := Gen.outside.Packet.sin_cos (α := α) lam
  let (sinb, cosb) := Gen.outside.Packet.sin_cos (α := α) xi
  let b := match self.mode with | Gen.projections.laea.Mode.Oblique => Gen.outside.Packet.add (α := α) (Gen.outside.Packet.add (α := α) (k (1.0 : α)) (Gen.outside.Packet.mul (α := α) (k self.sinb1) sinb)) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.cosb1) cosb) cos_lam) | _ => Gen.outside.Packet.add (α := α) (k (1.0 : α)) (Gen.outside.Packet.mul (α := α) cosb cos_lam)
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.Packet.ge (α := α) (Gen.outside.Packet.abs (α := α) b) (k (Gen.projections.laea.EPS10 (α := α) : α)))) = true) then
    return none
  let b'1 := Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.div (α := α) (k (2.0 : α)) b)
  let east := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.xmf) b'1) cosb) sin_lam
  let north := match self.mode with | Gen.projections.laea.Mode.Oblique => Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.ymf) b'1) (Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (k self.cosb1) sinb) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.sinb1) cosb) cos_lam)) | _ => Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) b'1 sinb) (k self.ymf)
  return if (Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) east) (Gen.outside.Packet.is_finite (α := α) north))) then some (east, north) else none

end ProjModel
