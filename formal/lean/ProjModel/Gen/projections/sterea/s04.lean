-- Written by formal/extract from src/projections/sterea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s01
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.projections.sterea.s00
import ProjModel.Gen.projections.sterea.s01
import ProjModel.Gen.projections.sterea.sterea_batch.vector.s03
import ProjModel.Gen.projections.unit_batch.s01
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sterea.Sterea.forward_lanes {α : Type} [Num α] (self : (Gen.projections.sterea.Sterea α)) (tok : Gen.outside.PacketToken) (lam : (Gen.outside.Packet α)) (phi : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let g := self.gauss
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) ((Gen.simd.kernels.latitude_in_domain (α := α)) tok phi) (Gen.outside.Packet.is_finite (α := α) lam))) = true) then
    return none
  let tangent := Gen.outside.Packet.tan (α := α) (Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul (α := α) (k (0.5 : α)) phi) (k (Rs.fracPi4 : α)))
  let chi := Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) (Gen.outside.Packet.atan (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k g.k) (Gen.outside.Packet.powf (α := α) tangent (k g.c))) ((Gen.projections.sterea.sterea_batch.vector.srat (α := α)) tok (Gen.outside.Packet.mul (α := α) (k g.e) (Gen.outside.Packet.sin_cos (α := α) phi).1) g.ratexp)))) (k (Rs.fracPi2 : α))
  let (sinc, cosc) := Gen.outside.Packet.sin_cos (α := α) chi
  let (sinl, cosl) := Gen.outside.Packet.sin_cos (α := α) (Gen.outside.Packet.mul (α := α) (k g.c) lam)
  let denom := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.add (α := α) (k (1.0 : α)) (Gen.outside.Packet.mul (α := α) (k self.sinc0) sinc)) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.cosc0) cosc) cosl)
  let scale := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (k self.k0) (k self.r2)) denom
  let east := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) scale cosc) sinl
  let north := Gen.outside.Packet.mul (α := α) scale (Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (k self.cosc0) sinc) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.sinc0) cosc) cosl))
  let usable := Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.gt (α := α) (Gen.outside.Packet.abs (α := α) denom) (k (0.0 : α))) (Gen.outside.Packet.is_finite (α := α) east)) (Gen.outside.Packet.is_finite (α := α) north)
  return if (Gen.outside.PacketMask.all (α := α) usable) then some (east, north) else none

@[nospecialize] def Gen.projections.sterea.Sterea.inverse_lanes {α : Type} [Num α] (self : (Gen.projections.sterea.Sterea α)) (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) (y : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let g := self.gauss
  let (x'1, y'2) := (Gen.outside.Packet.div (α := α) x (k self.k0), Gen.outside.Packet.div (α := α) y (k self.k0))
  let rho := Gen.outside.Packet.hypot (α := α) x'1 y'2
  let (sinc, cosc) := Gen.outside.Packet.sin_cos (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) (Gen.outside.Packet.atan2 (α := α) rho (k self.r2)))
  let sine_phi := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul (α := α) cosc (k self.sinc0)) (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) y'2 sinc) (k self.cosc0)) rho)
  let lam := Gen.outside.Packet.atan2 (α := α) (Gen.outside.Packet.mul (α := α) x'1 sinc) (Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) rho (k self.cosc0)) cosc) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) y'2 (k self.sinc0)) sinc))
  let in_domain := Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.gt (α := α) rho (k (0.0 : α))) ((Gen.simd.kernels.asin_in_domain (α := α)) tok sine_phi)) (Gen.outside.Packet.is_finite (α := α) lam)
  if ¬ ((Gen.outside.PacketMask.all (α := α) in_domain) = true) then
    return none
  let mut phi := (Gen.simd.kernels.asin (α := α)) tok sine_phi
  let num := Gen.outside.Packet.powf (α := α) (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.tan (α := α) (Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul (α := α) (k (0.5 : α)) phi) (k (Rs.fracPi4 : α)))) (k g.k)) (k ((1.0 : α) / g.c))
  let tolerance := k (Gen.projections.sterea.DEL_TOL (α := α) : α)
  let mut done := Gen.outside.Packet.lt (α := α) tolerance (k (0.0 : α))
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let next := Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) (Gen.outside.Packet.atan (α := α) (Gen.outside.Packet.mul (α := α) num ((Gen.projections.sterea.sterea_batch.vector.srat (α := α)) tok (Gen.outside.Packet.mul (α := α) (k g.e) (Gen.outside.Packet.sin_cos (α := α) phi).1) ((-0.5 : α) * g.e))))) (k (Rs.fracPi2 : α))
    let converged := Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) (Gen.outside.Packet.sub (α := α) next phi)) tolerance
    phi := (Gen.outside.Packet.select (α := α)) done phi next
    done := Gen.outside.PacketMask.or (α := α) done converged
    if (Gen.outside.PacketMask.all (α := α) done) = true then
      break
  return if (Gen.outside.PacketMask.all (α := α) done) then some (Gen.outside.Packet.div (α := α) lam (k g.c), phi) else none

@[nospecialize] def Gen.projections.sterea.Sterea.toUnitLanes {α : Type} [Num α] (self : (Gen.projections.sterea.Sterea α)) : (Gen.projections.unit_batch.UnitLanes α) :=
  let base : (Gen.projections.unit_batch.UnitLanes α) := { (default : (Gen.projections.unit_batch.UnitLanes α)) with forward := Gen.projections.sterea.Sterea.forward (α := α) self, inverse := Gen.projections.sterea.Sterea.inverse (α := α) self, forward_lanes := Gen.projections.sterea.Sterea.forward_lanes (α := α) self, inverse_lanes := Gen.projections.sterea.Sterea.inverse_lanes (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) ({ forward := base.forward, inverse := base.inverse, gpu_kernel := base.gpu_kernel } : (Gen.engine.Kernel α)) }

end ProjModel
