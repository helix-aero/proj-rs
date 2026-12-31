-- Written by formal/extract from src/projections/laea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s01
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.projections.laea.s00
import ProjModel.Gen.projections.laea.s01
import ProjModel.Gen.projections.laea.s03
import ProjModel.Gen.projections.unit_batch.s01
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.laea.Laea.inverse_lanes {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) (y : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let (x'1, y'2) := (Gen.outside.Packet.div (α := α) x (k self.dd), Gen.outside.Packet.mul (α := α) y (k self.dd))
  let rho := Gen.outside.Packet.hypot (α := α) x'1 y'2
  let argument := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (k (0.5 : α)) rho) (k self.rq)
  let in_domain := Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) rho) (Gen.outside.Packet.ge (α := α) rho (k (Gen.projections.laea.EPS10 (α := α) : α)))) ((Gen.simd.kernels.asin_in_domain (α := α)) tok argument)
  if ¬ ((Gen.outside.PacketMask.all (α := α) in_domain) = true) then
    return none
  let (sce, cce) := Gen.outside.Packet.sin_cos (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) ((Gen.simd.kernels.asin (α := α)) tok argument))
  let x'3 := Gen.outside.Packet.mul (α := α) x'1 sce
  let (ab, y'4) := match self.mode with | Gen.projections.laea.Mode.Oblique => (Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul (α := α) cce (k self.sinb1)) (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) y'2 sce) (k self.cosb1)) rho), Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) rho (k self.cosb1)) cce) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) y'2 (k self.sinb1)) sce)) | _ => (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) y'2 sce) rho, Gen.outside.Packet.mul (α := α) rho cce)
  if ¬ ((Gen.outside.PacketMask.all (α := α) ((Gen.simd.kernels.asin_in_domain (α := α)) tok ab)) = true) then
    return none
  let beta := (Gen.simd.kernels.asin (α := α)) tok ab
  let (sin_beta, cos_beta) := Gen.outside.Packet.sin_cos (α := α) beta
  let phi := (Gen.simd.kernels.auxlat_convert (α := α)) tok beta sin_beta cos_beta self.inv_coeffs
  let lam := Gen.outside.Packet.atan2 (α := α) x'3 y'4
  return if (Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) lam) (Gen.outside.Packet.is_finite (α := α) phi))) then some (lam, phi) else none

@[nospecialize] def Gen.projections.laea.Laea.toUnitLanes {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) : (Gen.projections.unit_batch.UnitLanes α) :=
  let base : (Gen.projections.unit_batch.UnitLanes α) := { (default : (Gen.projections.unit_batch.UnitLanes α)) with forward := Gen.projections.laea.Laea.forward (α := α) self, inverse := Gen.projections.laea.Laea.inverse (α := α) self, forward_lanes := Gen.projections.laea.Laea.forward_lanes (α := α) self, inverse_lanes := Gen.projections.laea.Laea.inverse_lanes (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) ({ forward := base.forward, inverse := base.inverse, gpu_kernel := base.gpu_kernel } : (Gen.engine.Kernel α)) }

end ProjModel
