-- Written by formal/extract from src/simd/drive.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.simd.drive.Groups (α : Type) where
  tok : Gen.outside.PacketToken
  kernel : (Gen.simd.Lanes α)
  in_a : (Array α)
  in_b : (Array α)
  out : ((Array α) × (Array α))
deriving Inhabited

@[nospecialize] def Gen.simd.drive.groups {α : Type} [Num α] (tok : Gen.outside.PacketToken) (kernel : (Gen.simd.Lanes α)) (in_a : (Array α)) (in_b : (Array α)) (out_a : (Array α)) (out_b : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut out_a := out_a
  let mut out_b := out_b
  let head := Rs.bitAnd (Int.ofNat in_a.size) (2 ^ 64 - 1 - (tok.width - (1 : Int)))
  for group in Rs.rangeI (0 : Int) (Int.tdiv head tok.width) do
    let at' := group * tok.width
    let a := Rs.slice in_a at' (at' + tok.width)
    let b := Rs.slice in_b at' (at' + tok.width)
    match kernel.lanes tok ((Gen.outside.Packet.load (α := α)) tok a) ((Gen.outside.Packet.load (α := α)) tok b) with
    | some (x, y) =>
      let (xs, ys) := (Gen.outside.Packet.to_array (α := α) x, Gen.outside.Packet.to_array (α := α) y)
      for lane in Rs.rangeI (0 : Int) tok.width do
        out_a := Rs.setIdx out_a (at' + lane) (Rs.idx xs lane)
        out_b := Rs.setIdx out_b (at' + lane) (Rs.idx ys lane)
    | _ =>
      for lane in Rs.rangeI (0 : Int) tok.width do
        let (first, second) := kernel.point (Rs.idx a lane) (Rs.idx b lane)
        out_a := Rs.setIdx out_a (at' + lane) first
        out_b := Rs.setIdx out_b (at' + lane) second
  for slot in Rs.rangeI head (Int.ofNat in_a.size) do
    let (first, second) := kernel.point (Rs.idx in_a slot) (Rs.idx in_b slot)
    out_a := Rs.setIdx out_a slot first
    out_b := Rs.setIdx out_b slot second
  return (out_a, out_b)

@[nospecialize] def Gen.simd.drive.Groups.call {α : Type} [Num α] (self : (Gen.simd.drive.Groups α)) : ((Array α) × (Array α)) := Id.run do
  let (out_a, out_b) := self.out
  let mut out_a := out_a
  let mut out_b := out_b
  let (t'2, t'3) := Gen.simd.drive.groups (α := α) self.tok self.kernel self.in_a self.in_b out_a out_b
  out_a := t'2
  out_b := t'3
  return (out_a, out_b)

@[nospecialize] def Gen.simd.drive.run_simd {α : Type} [Num α] (tok : Gen.outside.PacketToken) (kernel : (Gen.simd.Lanes α)) (in_a : (Array α)) (in_b : (Array α)) (out_a : (Array α)) (out_b : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut out_a := out_a
  let mut out_b := out_b
  let out := Gen.simd.drive.Groups.call (α := α) ({ tok := tok, kernel := kernel, in_a := in_a, in_b := in_b, out := (out_a, out_b) } : (Gen.simd.drive.Groups α))
  out_a := out.1
  out_b := out.2
  return (out_a, out_b)

structure Gen.simd.drive.Groups3 (α : Type) where
  tok : Gen.outside.PacketToken
  kernel : (Gen.simd.Lanes3 α)
  input : (Array (Array α))
  output : (Array (Array α))
deriving Inhabited

@[nospecialize] def Gen.simd.drive.groups3 {α : Type} [Num α] (tok : Gen.outside.PacketToken) (kernel : (Gen.simd.Lanes3 α)) (input : (Array (Array α))) (output : (Array (Array α))) : (Array (Array α)) := Id.run do
  let mut output := output
  let t'1 := input
  let ia := Rs.idx t'1 0
  let ib := Rs.idx t'1 1
  let ic := Rs.idx t'1 2
  let head := Rs.bitAnd (Int.ofNat ia.size) (2 ^ 64 - 1 - (tok.width - (1 : Int)))
  for group in Rs.rangeI (0 : Int) (Int.tdiv head tok.width) do
    let at' := group * tok.width
    let a := Rs.slice ia at' (at' + tok.width)
    let b := Rs.slice ib at' (at' + tok.width)
    let c := Rs.slice ic at' (at' + tok.width)
    match kernel.lanes tok ((Gen.outside.Packet.load (α := α)) tok a) ((Gen.outside.Packet.load (α := α)) tok b) ((Gen.outside.Packet.load (α := α)) tok c) with
    | some (x, y, z) =>
      let (xs, ys, zs) := (Gen.outside.Packet.to_array (α := α) x, Gen.outside.Packet.to_array (α := α) y, Gen.outside.Packet.to_array (α := α) z)
      for lane in Rs.rangeI (0 : Int) tok.width do
        output := Rs.setIdx output (0 : Int) (Rs.setIdx (Rs.idx output (0 : Int)) (at' + lane) (Rs.idx xs lane))
        output := Rs.setIdx output (1 : Int) (Rs.setIdx (Rs.idx output (1 : Int)) (at' + lane) (Rs.idx ys lane))
        output := Rs.setIdx output (2 : Int) (Rs.setIdx (Rs.idx output (2 : Int)) (at' + lane) (Rs.idx zs lane))
    | _ =>
      for lane in Rs.rangeI (0 : Int) tok.width do
        let (first, second, third) := kernel.point (Rs.idx a lane) (Rs.idx b lane) (Rs.idx c lane)
        output := Rs.setIdx output (0 : Int) (Rs.setIdx (Rs.idx output (0 : Int)) (at' + lane) first)
        output := Rs.setIdx output (1 : Int) (Rs.setIdx (Rs.idx output (1 : Int)) (at' + lane) second)
        output := Rs.setIdx output (2 : Int) (Rs.setIdx (Rs.idx output (2 : Int)) (at' + lane) third)
  for slot in Rs.rangeI head (Int.ofNat ia.size) do
    let (first, second, third) := kernel.point (Rs.idx ia slot) (Rs.idx ib slot) (Rs.idx ic slot)
    output := Rs.setIdx output (0 : Int) (Rs.setIdx (Rs.idx output (0 : Int)) slot first)
    output := Rs.setIdx output (1 : Int) (Rs.setIdx (Rs.idx output (1 : Int)) slot second)
    output := Rs.setIdx output (2 : Int) (Rs.setIdx (Rs.idx output (2 : Int)) slot third)
  return output

@[nospecialize] def Gen.simd.drive.Groups3.call {α : Type} [Num α] (self : (Gen.simd.drive.Groups3 α)) : (Array (Array α)) := Id.run do
  let mut output := self.output
  let t'2 := Gen.simd.drive.groups3 (α := α) self.tok self.kernel self.input output
  output := t'2
  return output

@[nospecialize] def Gen.simd.drive.run3_simd {α : Type} [Num α] (tok : Gen.outside.PacketToken) (kernel : (Gen.simd.Lanes3 α)) (input : (Array (Array α))) (output : (Array (Array α))) : (Array (Array α)) := Id.run do
  let mut output := output
  output := Gen.simd.drive.Groups3.call (α := α) ({ tok := tok, kernel := kernel, input := input, output := output } : (Gen.simd.drive.Groups3 α))
  return output

end ProjModel
