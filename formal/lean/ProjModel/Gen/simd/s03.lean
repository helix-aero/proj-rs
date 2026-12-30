-- Written by formal/extract from src/simd/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.drive.s02
import ProjModel.Gen.simd.neon.s01
import ProjModel.Gen.simd.s01
import ProjModel.Gen.simd.v4.s01
import ProjModel.Gen.simd.v8.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.run {α : Type} [Num α] (kernel : (Gen.simd.Lanes α)) (in_a : (Array α)) (in_b : (Array α)) (out_a : (Array α)) (out_b : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut out_a := out_a
  let mut out_b := out_b
  let n := Int.ofNat in_a.size
  if True then
    if True then
      match Gen.simd.v8.Avx512.detect (α := α) with
      | some tok =>
        let (t'2, t'3) := Gen.simd.drive.run_simd (α := α) ({ width := (8 : Int) } : Gen.outside.PacketToken) kernel in_a in_b out_a out_b
        out_a := t'2
        out_b := t'3
        return (out_a, out_b)
      | _ =>
        pure ()
      match Gen.simd.v4.Avx2.detect (α := α) with
      | some tok =>
        let (t'5, t'6) := Gen.simd.drive.run_simd (α := α) ({ width := (4 : Int) } : Gen.outside.PacketToken) kernel in_a in_b out_a out_b
        out_a := t'5
        out_b := t'6
        return (out_a, out_b)
      | _ =>
        pure ()
    match Gen.simd.neon.Neon.detect (α := α) with
    | some tok =>
      let (t'8, t'9) := Gen.simd.drive.run_simd (α := α) ({ width := (4 : Int) } : Gen.outside.PacketToken) kernel in_a in_b out_a out_b
      out_a := t'8
      out_b := t'9
      return (out_a, out_b)
    | _ =>
      pure ()
  let (t'11, t'12) := Gen.simd.scalar (α := α) kernel in_a in_b out_a out_b
  out_a := t'11
  out_b := t'12
  return (out_a, out_b)

@[nospecialize] def Gen.simd.run3 {α : Type} [Num α] (kernel : (Gen.simd.Lanes3 α)) (input : (Array (Array α))) (output : (Array (Array α))) : (Array (Array α)) := Id.run do
  let mut output := output
  let n := Int.ofNat (Rs.idx input (0 : Int)).size
  if True then
    if True then
      match Gen.simd.v8.Avx512.detect (α := α) with
      | some tok =>
        let t'2 := Gen.simd.drive.run3_simd (α := α) ({ width := (8 : Int) } : Gen.outside.PacketToken) kernel input output
        output := t'2
        return output
      | _ =>
        pure ()
      match Gen.simd.v4.Avx2.detect (α := α) with
      | some tok =>
        let t'4 := Gen.simd.drive.run3_simd (α := α) ({ width := (4 : Int) } : Gen.outside.PacketToken) kernel input output
        output := t'4
        return output
      | _ =>
        pure ()
    match Gen.simd.neon.Neon.detect (α := α) with
    | some tok =>
      let t'6 := Gen.simd.drive.run3_simd (α := α) ({ width := (4 : Int) } : Gen.outside.PacketToken) kernel input output
      output := t'6
      return output
    | _ =>
      pure ()
  let t'8 := Gen.simd.scalar3 (α := α) kernel input output
  output := t'8
  return output

end ProjModel
