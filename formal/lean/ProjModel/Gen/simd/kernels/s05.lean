-- Written by formal/extract from src/simd/kernels.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.outside.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.kernels.phi2 {α : Type} [Num α] (tok : Gen.outside.PacketToken) (ts : (Gen.outside.Packet α)) (e : α) : (Gen.outside.Packet α) := Id.run do
  let NUMIT : Int := (5 : Int)
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let one := k (1.0 : α)
  let rooteps := Num.sqrt (Num.epsilon : α)
  let tol := rooteps / (10.0 : α)
  let tmax := (2.0 : α) / rooteps
  let e2m := (1.0 : α) - (e * e)
  let taup := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.div (α := α) one ts) ts) (k (2.0 : α))
  let stol := Gen.outside.Packet.mul (α := α) (k tol) (Gen.outside.Packet.max' (α := α) one (Gen.outside.Packet.abs (α := α) taup))
  let large := Gen.outside.Packet.gt (α := α) (Gen.outside.Packet.abs (α := α) taup) (k (70.0 : α))
  let mut tau := (Gen.outside.Packet.select (α := α)) large (Gen.outside.Packet.mul (α := α) taup (k (Num.exp (e * (Num.atanh e))))) (Gen.outside.Packet.div (α := α) taup (k e2m))
  let mut active := Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) tau) (k tmax)
  for _ in Rs.rangeI (0 : Int) NUMIT do
    if ¬ ((Gen.outside.PacketMask.any (α := α) active) = true) then
      break
    let tau1 := Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.mul_add (α := α) tau tau one)
    let sig := Gen.outside.Packet.sinh (α := α) (Gen.outside.Packet.mul (α := α) (k e) (Gen.outside.Packet.atanh (α := α) (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (k e) tau) tau1)))
    let taupa := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.mul_add (α := α) sig sig one)) tau (Gen.outside.Packet.neg (α := α) (Gen.outside.Packet.mul (α := α) sig tau1))
    let dtau := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.sub (α := α) taup taupa) (Gen.outside.Packet.mul_add (α := α) (k e2m) (Gen.outside.Packet.mul (α := α) tau tau) one)) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k e2m) tau1) (Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.mul_add (α := α) taupa taupa one)))
    tau := (Gen.outside.Packet.select (α := α)) active (Gen.outside.Packet.add (α := α) tau dtau) tau
    active := Gen.outside.PacketMask.and (α := α) active (Gen.outside.Packet.ge (α := α) (Gen.outside.Packet.abs (α := α) dtau) stol)
  return Gen.outside.Packet.atan (α := α) tau

end ProjModel
