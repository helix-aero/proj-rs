-- Written by formal/extract from src/projections/unit_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gpu.program
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.simd.kernels.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.unit_batch.UnitLanes (α : Type) where
  forward : (α → α → (Except Gen.engine.TransformError (α × α)))
  inverse : (α → α → (Except Gen.engine.TransformError (α × α)))
  gpu_kernel : (Gen.proj.Direction → (Option (Gen.gpu.program.GpuOp α)))
  forward_lanes : (Gen.outside.PacketToken → (Gen.outside.Packet α) → (Gen.outside.Packet α) → (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))))
  inverse_lanes : (Gen.outside.PacketToken → (Gen.outside.Packet α) → (Gen.outside.Packet α) → (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))))
deriving Inhabited

structure Gen.projections.unit_batch.Forward (α : Type) where
  f0 : (Gen.projections.unit_batch.UnitLanes α)
  f1 : (Gen.ellipsoid.Ellipsoid α)
deriving Inhabited

@[nospecialize] def Gen.projections.unit_batch.Forward.lanes {α : Type} [Num α] (self : (Gen.projections.unit_batch.Forward α)) (tok : Gen.outside.PacketToken) (lam : (Gen.outside.Packet α)) (phi : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := do
  let a := (Gen.outside.Packet.splat (α := α)) tok (Gen.ellipsoid.Ellipsoid.a' (α := α) self.f1)
  let t'1 ← self.f0.forward_lanes tok lam phi
  let (x, y) := t'1
  some (Gen.outside.Packet.mul (α := α) a x, Gen.outside.Packet.mul (α := α) a y)

@[nospecialize] def Gen.projections.unit_batch.Forward.point {α : Type} [Num α] (self : (Gen.projections.unit_batch.Forward α)) (lam : α) (phi : α) : (α × α) :=
  (Option.map (fun ((x, y) : (α × α)) => ((Gen.ellipsoid.Ellipsoid.a' (α := α) self.f1) * x, (Gen.ellipsoid.Ellipsoid.a' (α := α) self.f1) * y)) (self.f0.forward lam phi).toOption).getD ((Num.nan : α), (Num.nan : α))

structure Gen.projections.unit_batch.Inverse (α : Type) where
  f0 : (Gen.projections.unit_batch.UnitLanes α)
  f1 : (Gen.ellipsoid.Ellipsoid α)
deriving Inhabited

@[nospecialize] def Gen.projections.unit_batch.Inverse.lanes {α : Type} [Num α] (self : (Gen.projections.unit_batch.Inverse α)) (tok : Gen.outside.PacketToken) (east : (Gen.outside.Packet α)) (north : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))) := do
  let ra := (Gen.outside.Packet.splat (α := α)) tok (Gen.ellipsoid.Ellipsoid.ra' (α := α) self.f1)
  let to_degrees := (Gen.outside.Packet.splat (α := α)) tok (Gen.simd.kernels.RAD_TO_DEG (α := α) : α)
  let t'1 ← self.f0.inverse_lanes tok (Gen.outside.Packet.mul (α := α) east ra) (Gen.outside.Packet.mul (α := α) north ra)
  let (lam, phi) := t'1
  some (Gen.outside.Packet.mul (α := α) lam to_degrees, Gen.outside.Packet.mul (α := α) phi to_degrees)

@[nospecialize] def Gen.projections.unit_batch.Inverse.point {α : Type} [Num α] (self : (Gen.projections.unit_batch.Inverse α)) (east : α) (north : α) : (α × α) :=
  (let ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) self.f1; (Option.map (fun ((lam, phi) : (α × α)) => (Rs.toDegrees lam, Rs.toDegrees phi)) (self.f0.inverse (east * ra) (north * ra)).toOption).getD ((Num.nan : α), (Num.nan : α)))

structure Gen.projections.unit_batch.UnitBatch (α : Type) where
  f0 : (Gen.projections.unit_batch.UnitLanes α)
  f1 : (Gen.ellipsoid.Ellipsoid α)
deriving Inhabited

end ProjModel
