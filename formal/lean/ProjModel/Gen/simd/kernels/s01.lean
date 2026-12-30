-- Written by formal/extract from src/simd/kernels.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.kernels.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.kernels.adjlon {α : Type} [Num α] (tok : Gen.outside.PacketToken) (lon : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value; let in_range := Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) lon) (k ((Num.pi : α) + (1.0e-12 : α))); let shifted := Gen.outside.Packet.add (α := α) lon (k (Num.pi : α)); let wrapped := Gen.outside.Packet.sub (α := α) shifted (Gen.outside.Packet.mul (α := α) (k (Rs.tau : α)) (Gen.outside.Packet.floor (α := α) (Gen.outside.Packet.div (α := α) shifted (k (Rs.tau : α))))); (Gen.outside.Packet.select (α := α)) in_range lon (Gen.outside.Packet.sub (α := α) wrapped (k (Num.pi : α))))

@[nospecialize] def Gen.simd.kernels.latitude_in_domain {α : Type} [Num α] (tok : Gen.outside.PacketToken) (lat_rad : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) lat_rad) (Gen.outside.Packet.le (α := α) (Gen.outside.Packet.abs (α := α) lat_rad) ((Gen.outside.Packet.splat (α := α)) tok ((Rs.fracPi2 : α) + (1.0e-12 : α))))

@[nospecialize] def Gen.simd.kernels.asin_in_domain {α : Type} [Num α] (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  Gen.outside.Packet.le (α := α) (Gen.outside.Packet.abs (α := α) x) ((Gen.outside.Packet.splat (α := α)) tok (Gen.simd.kernels.ASIN_LIMIT (α := α) : α))

@[nospecialize] def Gen.simd.kernels.auxlat_convert {α : Type} [Num α] (tok : Gen.outside.PacketToken) (zeta : (Gen.outside.Packet α)) (sin_zeta : (Gen.outside.Packet α)) (cos_zeta : (Gen.outside.Packet α)) (f : (Array α)) : (Gen.outside.Packet α) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let x := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) (Gen.outside.Packet.sub (α := α) cos_zeta sin_zeta)) (Gen.outside.Packet.add (α := α) cos_zeta sin_zeta)
  let mut u0 := (Gen.outside.Packet.zero (α := α)) tok
  let mut u1 := (Gen.outside.Packet.zero (α := α)) tok
  for coefficient in f.reverse do
    let next := Gen.outside.Packet.mul_add (α := α) x u0 (Gen.outside.Packet.sub (α := α) (k coefficient) u1)
    u1 := u0
    u0 := next
  return Gen.outside.Packet.add (α := α) zeta (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) sin_zeta) cos_zeta) u0)

end ProjModel
