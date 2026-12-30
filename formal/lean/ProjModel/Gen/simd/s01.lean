-- Written by formal/extract from src/simd/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.simd.Lanes3 (α : Type) where
  point : (α → α → α → (α × α × α))
  lanes : (Gen.outside.PacketToken → (Gen.outside.Packet α) → (Gen.outside.Packet α) → (Gen.outside.Packet α) → (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α) × (Gen.outside.Packet α))))
deriving Inhabited

structure Gen.simd.Lanes (α : Type) where
  point : (α → α → (α × α))
  lanes : (Gen.outside.PacketToken → (Gen.outside.Packet α) → (Gen.outside.Packet α) → (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α))))
deriving Inhabited

@[nospecialize] def Gen.simd.scalar {α : Type} [Num α] (kernel : (Gen.simd.Lanes α)) (in_a : (Array α)) (in_b : (Array α)) (out_a : (Array α)) (out_b : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut out_a := out_a
  let mut out_b := out_b
  for slot in Rs.rangeI (0 : Int) (Int.ofNat in_a.size) do
    let (first, second) := kernel.point (Rs.idx in_a slot) (Rs.idx in_b slot)
    out_a := Rs.setIdx out_a slot first
    out_b := Rs.setIdx out_b slot second
  return (out_a, out_b)

@[nospecialize] def Gen.simd.scalar3 {α : Type} [Num α] (kernel : (Gen.simd.Lanes3 α)) (input : (Array (Array α))) (output : (Array (Array α))) : (Array (Array α)) := Id.run do
  let mut output := output
  let t'1 := input
  let ia := Rs.idx t'1 0
  let ib := Rs.idx t'1 1
  let ic := Rs.idx t'1 2
  for slot in Rs.rangeI (0 : Int) (Int.ofNat ia.size) do
    let (first, second, third) := kernel.point (Rs.idx ia slot) (Rs.idx ib slot) (Rs.idx ic slot)
    output := Rs.setIdx output (0 : Int) (Rs.setIdx (Rs.idx output (0 : Int)) slot first)
    output := Rs.setIdx output (1 : Int) (Rs.setIdx (Rs.idx output (1 : Int)) slot second)
    output := Rs.setIdx output (2 : Int) (Rs.setIdx (Rs.idx output (2 : Int)) slot third)
  return output

end ProjModel
