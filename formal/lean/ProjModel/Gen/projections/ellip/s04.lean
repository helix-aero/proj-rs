-- Written by formal/extract from src/projections/ellip.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s01
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.projections.ellip.s00
import ProjModel.Gen.projections.ellip.s01
import ProjModel.Gen.projections.ellip.somerc_batch.vector.s03
import ProjModel.Gen.projections.unit_batch.s01
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ellip.Somerc.forward_lanes {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) (tok : Gen.outside.PacketToken) (lam : (Gen.outside.Packet α)) (phi : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) ((Gen.simd.kernels.latitude_in_domain (α := α)) tok phi) (Gen.outside.Packet.is_finite (α := α) lam))) = true) then
    return none
  let sp := Gen.outside.Packet.mul (α := α) (k self.e) (Gen.outside.Packet.sin_cos (α := α) phi).1
  let inner := Gen.outside.Packet.mul (α := α) (k self.c) (Gen.outside.Packet.sub (α := α) ((Gen.projections.ellip.somerc_batch.vector.isometric (α := α)) tok phi) (Gen.outside.Packet.mul (α := α) (k self.hlf_e) ((Gen.projections.ellip.somerc_batch.vector.log_ratio (α := α)) tok sp)))
  let phip := Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) (Gen.outside.Packet.atan (α := α) (Gen.outside.Packet.exp (α := α) (Gen.outside.Packet.add (α := α) inner (k self.k))))) (k (Rs.fracPi2 : α))
  let (sin_phip, cp) := Gen.outside.Packet.sin_cos (α := α) phip
  let (sin_lamp, cos_lamp) := Gen.outside.Packet.sin_cos (α := α) (Gen.outside.Packet.mul (α := α) (k self.c) lam)
  let sine_phipp := Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (k self.cosp0) sin_phip) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.sinp0) cp) cos_lamp)
  if ¬ ((Gen.outside.PacketMask.all (α := α) ((Gen.simd.kernels.asin_in_domain (α := α)) tok sine_phipp)) = true) then
    return none
  let phipp := (Gen.simd.kernels.asin (α := α)) tok sine_phipp
  let side := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul (α := α) (k self.sinp0) sin_phip) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.cosp0) cp) cos_lamp)
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.Packet.ge (α := α) side (k (0.0 : α)))) = true) then
    return none
  let sine_lampp := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) cp sin_lamp) (Gen.outside.Packet.sin_cos (α := α) phipp).2
  if ¬ ((Gen.outside.PacketMask.all (α := α) ((Gen.simd.kernels.asin_in_domain (α := α)) tok sine_lampp)) = true) then
    return none
  let lampp := (Gen.simd.kernels.asin (α := α)) tok sine_lampp
  let east := Gen.outside.Packet.mul (α := α) (k self.kr) lampp
  let north := Gen.outside.Packet.mul (α := α) (k self.kr) ((Gen.projections.ellip.somerc_batch.vector.isometric (α := α)) tok phipp)
  return if (Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) east) (Gen.outside.Packet.is_finite (α := α) north))) then some (east, north) else none

@[nospecialize] def Gen.projections.ellip.Somerc.inverse_lanes {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) (y : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let phipp := Gen.outside.Packet.mul (α := α) (k (2.0 : α)) (Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.atan (α := α) (Gen.outside.Packet.exp (α := α) (Gen.outside.Packet.div (α := α) y (k self.kr)))) (k (Rs.fracPi4 : α)))
  let lampp := Gen.outside.Packet.div (α := α) x (k self.kr)
  let (sin_phipp, cp) := Gen.outside.Packet.sin_cos (α := α) phipp
  let (sin_lampp, cos_lampp) := Gen.outside.Packet.sin_cos (α := α) lampp
  let sine_phip := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul (α := α) (k self.cosp0) sin_phipp) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.sinp0) cp) cos_lampp)
  if ¬ ((Gen.outside.PacketMask.all (α := α) ((Gen.simd.kernels.asin_in_domain (α := α)) tok sine_phip)) = true) then
    return none
  let mut phip := (Gen.simd.kernels.asin (α := α)) tok sine_phip
  let side := Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k self.cosp0) cp) cos_lampp) (Gen.outside.Packet.mul (α := α) (k self.sinp0) sin_phipp)
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.Packet.ge (α := α) side (k (0.0 : α)))) = true) then
    return none
  let sine_lamp := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) cp sin_lampp) (Gen.outside.Packet.sin_cos (α := α) phip).2
  if ¬ ((Gen.outside.PacketMask.all (α := α) ((Gen.simd.kernels.asin_in_domain (α := α)) tok sine_lamp)) = true) then
    return none
  let lamp := (Gen.simd.kernels.asin (α := α)) tok sine_lamp
  let con := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.sub (α := α) (k self.k) ((Gen.projections.ellip.somerc_batch.vector.isometric (α := α)) tok phip)) (k self.c)
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.Packet.is_finite (α := α) con)) = true) then
    return none
  let mut done := Gen.outside.Packet.gt (α := α) (k (0.0 : α)) (k (0.0 : α))
  for _ in Rs.rangeI (0 : Int) (6 : Int) do
    let (sin_phip, cos_phip) := Gen.outside.Packet.sin_cos (α := α) phip
    let esp := Gen.outside.Packet.mul (α := α) (k self.e) sin_phip
    let delp := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.add (α := α) con ((Gen.projections.ellip.somerc_batch.vector.isometric (α := α)) tok phip)) (Gen.outside.Packet.mul (α := α) (k self.hlf_e) ((Gen.projections.ellip.somerc_batch.vector.log_ratio (α := α)) tok esp))) (Gen.outside.Packet.sub (α := α) (k (1.0 : α)) (Gen.outside.Packet.mul (α := α) esp esp))) cos_phip) (k self.rone_es)
    phip := (Gen.outside.Packet.select (α := α)) done phip (Gen.outside.Packet.sub (α := α) phip delp)
    done := Gen.outside.PacketMask.or (α := α) done (Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) delp) (k (1.0e-10 : α)))
    if (Gen.outside.PacketMask.all (α := α) done) = true then
      break
  return if (Gen.outside.PacketMask.all (α := α) done) then some (Gen.outside.Packet.div (α := α) lamp (k self.c), phip) else none

@[nospecialize] def Gen.projections.ellip.Somerc.toUnitLanes {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) : (Gen.projections.unit_batch.UnitLanes α) :=
  let base : (Gen.projections.unit_batch.UnitLanes α) := { (default : (Gen.projections.unit_batch.UnitLanes α)) with forward := Gen.projections.ellip.Somerc.forward (α := α) self, inverse := Gen.projections.ellip.Somerc.inverse (α := α) self, forward_lanes := Gen.projections.ellip.Somerc.forward_lanes (α := α) self, inverse_lanes := Gen.projections.ellip.Somerc.inverse_lanes (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) ({ forward := base.forward, inverse := base.inverse, gpu_kernel := base.gpu_kernel } : (Gen.engine.Kernel α)) }

end ProjModel
