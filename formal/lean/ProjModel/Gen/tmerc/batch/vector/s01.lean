-- Written by formal/extract from src/tmerc/batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc.batch.vector.clenshaw_complex {α : Type} [Num α] (tok : Gen.outside.PacketToken) (a : (Array α)) (sin_arg_r : (Gen.outside.Packet α)) (cos_arg_r : (Gen.outside.Packet α)) (sinh_arg_i : (Gen.outside.Packet α)) (cosh_arg_i : (Gen.outside.Packet α)) : ((Gen.outside.Packet α) × (Gen.outside.Packet α)) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let mut r := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) cos_arg_r) cosh_arg_i
  let mut i := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k (-2.0 : α)) sin_arg_r) sinh_arg_i
  let mut hr1 := (Gen.outside.Packet.zero (α := α)) tok
  let mut hi1 := (Gen.outside.Packet.zero (α := α)) tok
  let mut hi := (Gen.outside.Packet.zero (α := α)) tok
  let mut hr := k (Rs.idx a ((Gen.tmerc.ORDER (α := α) : Int) - (1 : Int)))
  for idx in (Rs.rangeI (0 : Int) ((Gen.tmerc.ORDER (α := α) : Int) - (1 : Int))).reverse do
    let hr2 := hr1
    let hi2 := hi1
    hr1 := hr
    hi1 := hi
    hr := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) i) hi1 (Gen.outside.Packet.mul_add (α := α) r hr1 (Gen.outside.Packet.sub (α := α) (k (Rs.idx a idx)) hr2))
    hi := Gen.outside.Packet.mul_add (α := α) r hi1 (Gen.outside.Packet.mul_add (α := α) i hr1 (Gen.outside.Packet.neg (α := α) hi2))
  r := Gen.outside.Packet.mul (α := α) sin_arg_r cosh_arg_i
  i := Gen.outside.Packet.mul (α := α) cos_arg_r sinh_arg_i
  return (Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) i) hi (Gen.outside.Packet.mul (α := α) r hr), Gen.outside.Packet.mul_add (α := α) r hi (Gen.outside.Packet.mul (α := α) i hr))

@[nospecialize] def Gen.tmerc.batch.vector.gatg {α : Type} [Num α] (tok : Gen.outside.PacketToken) (p1 : (Array α)) (b : (Gen.outside.Packet α)) (cos_2b : (Gen.outside.Packet α)) (sin_2b : (Gen.outside.Packet α)) : (Gen.outside.Packet α) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  let two := Gen.outside.Packet.mul (α := α) (k (2.0 : α)) cos_2b
  let mut h2 := (Gen.outside.Packet.zero (α := α)) tok
  let mut h1 := k (Rs.idx p1 ((Gen.tmerc.ORDER (α := α) : Int) - (1 : Int)))
  let mut h := (Gen.outside.Packet.zero (α := α)) tok
  for idx in (Rs.rangeI (0 : Int) ((Gen.tmerc.ORDER (α := α) : Int) - (1 : Int))).reverse do
    h := Gen.outside.Packet.mul_add (α := α) two h1 (Gen.outside.Packet.sub (α := α) (k (Rs.idx p1 idx)) h2)
    h2 := h1
    h1 := h
  return Gen.outside.Packet.mul_add (α := α) h sin_2b b

end ProjModel
