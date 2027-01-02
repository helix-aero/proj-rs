-- Written by formal/extract from src/simd/math.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.fmath
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.math.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.math.estrin4 {α : Type} [Num α] (x : (Gen.outside.Packet α)) (c : (Array α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) x value; let x2 := Gen.outside.Packet.mul (α := α) x x; let low := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (1 : Int))) (k (Rs.idx c (0 : Int))); let mid := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (3 : Int))) (k (Rs.idx c (2 : Int))); Gen.outside.Packet.mul_add (α := α) x2 (Gen.outside.Packet.mul_add (α := α) x2 (k (Rs.idx c (4 : Int))) mid) low)

@[nospecialize] def Gen.simd.math.patch_lanes {α : Type} [Num α] (input : (Gen.outside.Packet α)) (result : (Gen.outside.Packet α)) (bad : Gen.outside.PacketMask) (function : (α → α)) : (Gen.outside.Packet α) := Id.run do
  let bits := Gen.outside.PacketMask.bits (α := α) bad
  let inputs := Gen.outside.Packet.to_array (α := α) input
  let mut out := Gen.outside.Packet.to_array (α := α) result
  for t'2 in Rs.rangeI 0 (Int.ofNat out.size) do
    let lane := t'2
    let t'5 := t'2
    if (Rs.bitAnd (Rs.shr bits lane) (1 : Int)) = (1 : Int) then
      out := Rs.setIdx out t'5 (function (Rs.idx inputs lane))
  return Gen.outside.Packet.reload (α := α) result out

@[nospecialize] def Gen.simd.math.patch {α : Type} [Num α] (input : (Gen.outside.Packet α)) (result : (Gen.outside.Packet α)) (bad : Gen.outside.PacketMask) (function : (α → α)) : (Gen.outside.Packet α) :=
  if (Gen.outside.PacketMask.any (α := α) bad) = true then ((Gen.simd.math.patch_lanes (α := α)) input result bad function) else result

@[nospecialize] def Gen.simd.math.estrin5_monic {α : Type} [Num α] (x : (Gen.outside.Packet α)) (c : (Array α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) x value; let x2 := Gen.outside.Packet.mul (α := α) x x; let x4 := Gen.outside.Packet.mul (α := α) x2 x2; let low := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (1 : Int))) (k (Rs.idx c (0 : Int))); let mid := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (3 : Int))) (k (Rs.idx c (2 : Int))); let high := Gen.outside.Packet.add (α := α) x (k (Rs.idx c (4 : Int))); Gen.outside.Packet.mul_add (α := α) x4 high (Gen.outside.Packet.mul_add (α := α) x2 mid low))

@[nospecialize] def Gen.simd.math.atan_rational {α : Type} [Num α] (z : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let zz := Gen.outside.Packet.mul (α := α) z z; let p := (Gen.simd.math.estrin4 (α := α)) zz (Gen.simd.math.ATAN_P (α := α) : (Array α)); let q := (Gen.simd.math.estrin5_monic (α := α)) zz (Gen.simd.math.ATAN_Q (α := α) : (Array α)); Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.div (α := α) p q) (Gen.outside.Packet.mul (α := α) z zz) z)

@[nospecialize] def Gen.simd.math.patch2_lanes {α : Type} [Num α] (first : (Gen.outside.Packet α)) (second : (Gen.outside.Packet α)) (result : (Gen.outside.Packet α)) (bad : Gen.outside.PacketMask) (function : (α → α → α)) : (Gen.outside.Packet α) := Id.run do
  let bits := Gen.outside.PacketMask.bits (α := α) bad
  let firsts := Gen.outside.Packet.to_array (α := α) first
  let seconds := Gen.outside.Packet.to_array (α := α) second
  let mut out := Gen.outside.Packet.to_array (α := α) result
  for t'2 in Rs.rangeI 0 (Int.ofNat out.size) do
    let lane := t'2
    let t'5 := t'2
    if (Rs.bitAnd (Rs.shr bits lane) (1 : Int)) = (1 : Int) then
      out := Rs.setIdx out t'5 (function (Rs.idx firsts lane) (Rs.idx seconds lane))
  return Gen.outside.Packet.reload (α := α) result out

@[nospecialize] def Gen.simd.math.patch2 {α : Type} [Num α] (first : (Gen.outside.Packet α)) (second : (Gen.outside.Packet α)) (result : (Gen.outside.Packet α)) (bad : Gen.outside.PacketMask) (function : (α → α → α)) : (Gen.outside.Packet α) :=
  if (Gen.outside.PacketMask.any (α := α) bad) = true then ((Gen.simd.math.patch2_lanes (α := α)) first second result bad function) else result

@[nospecialize] def Gen.simd.math.estrin12 {α : Type} [Num α] (x : (Gen.outside.Packet α)) (c : (Array α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) x value; let x2 := Gen.outside.Packet.mul (α := α) x x; let x4 := Gen.outside.Packet.mul (α := α) x2 x2; let x8 := Gen.outside.Packet.mul (α := α) x4 x4; let a0 := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (1 : Int))) (k (Rs.idx c (0 : Int))); let a1 := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (3 : Int))) (k (Rs.idx c (2 : Int))); let a2 := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (5 : Int))) (k (Rs.idx c (4 : Int))); let a3 := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (7 : Int))) (k (Rs.idx c (6 : Int))); let a4 := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (9 : Int))) (k (Rs.idx c (8 : Int))); let a5 := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (11 : Int))) (k (Rs.idx c (10 : Int))); let b0 := Gen.outside.Packet.mul_add (α := α) x2 a1 a0; let b1 := Gen.outside.Packet.mul_add (α := α) x2 a3 a2; let b2 := Gen.outside.Packet.mul_add (α := α) x2 a5 a4; Gen.outside.Packet.mul_add (α := α) x8 b2 (Gen.outside.Packet.mul_add (α := α) x4 b1 b0))

@[nospecialize] def Gen.simd.math.exp_reduced {α : Type} [Num α] (r : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let p := (Gen.simd.math.estrin12 (α := α)) r (Gen.simd.math.EXP_COEFFS (α := α) : (Array α)); Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.mul (α := α) r r) p r) (Gen.outside.Packet.splat_like (α := α) r (1.0 : α)))

@[nospecialize] def Gen.simd.math.centered_mantissa {α : Type} [Num α] (x : (Gen.outside.Packet α)) : ((Gen.outside.Packet α) × (Gen.outside.Packet α)) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) x value; let (m, e) := Gen.outside.Packet.split_exponent (α := α) x; let high := Gen.outside.Packet.gt (α := α) m (k (Gen.simd.math.SQRT_2 (α := α) : α)); ((Gen.outside.Packet.select (α := α)) high (Gen.outside.Packet.mul (α := α) m (k (0.5 : α))) m, (Gen.outside.Packet.select (α := α)) high (Gen.outside.Packet.add (α := α) e (k (1.0 : α))) e))

@[nospecialize] def Gen.simd.math.estrin5 {α : Type} [Num α] (x : (Gen.outside.Packet α)) (c : (Array α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) x value; let x2 := Gen.outside.Packet.mul (α := α) x x; let x4 := Gen.outside.Packet.mul (α := α) x2 x2; let low := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (1 : Int))) (k (Rs.idx c (0 : Int))); let mid := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (3 : Int))) (k (Rs.idx c (2 : Int))); let high := Gen.outside.Packet.mul_add (α := α) x (k (Rs.idx c (5 : Int))) (k (Rs.idx c (4 : Int))); Gen.outside.Packet.mul_add (α := α) x4 high (Gen.outside.Packet.mul_add (α := α) x2 mid low))

@[nospecialize] def Gen.simd.math.positive_normal {α : Type} [Num α] (x : (Gen.outside.Packet α)) : Gen.outside.PacketMask :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) x value; Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.ge (α := α) x (k (2.2250738585072014e-308 : α))) (Gen.outside.Packet.le (α := α) x (k (1.7976931348623157e308 : α))))

@[nospecialize] def Gen.simd.math.log1p_from {α : Type} [Num α] (u : (Gen.outside.Packet α)) (arg : (Gen.outside.Packet α)) (log_arg : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let one := Gen.outside.Packet.splat_like (α := α) u (1.0 : α); let unchanged := Gen.outside.Packet.eq (α := α) arg one; (Gen.outside.Packet.select (α := α)) unchanged u (Gen.outside.Packet.mul (α := α) log_arg (Gen.outside.Packet.div (α := α) u (Gen.outside.Packet.sub (α := α) arg one))))

@[nospecialize] def Gen.simd.math.log_dd {α : Type} [Num α] (x : (Gen.outside.Packet α)) : ((Gen.outside.Packet α) × (Gen.outside.Packet α)) := Id.run do
  let k := fun value => Gen.outside.Packet.splat_like (α := α) x value
  let (m, e) := (Gen.simd.math.centered_mantissa (α := α)) x
  let f := Gen.outside.Packet.sub (α := α) m (k (1.0 : α))
  let d_hi := Gen.outside.Packet.add (α := α) (k (2.0 : α)) f
  let d_lo := Gen.outside.Packet.sub (α := α) f (Gen.outside.Packet.sub (α := α) d_hi (k (2.0 : α)))
  let s0 := Gen.outside.Packet.div (α := α) f d_hi
  let residual := Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) s0) d_hi f) (Gen.outside.Packet.mul (α := α) s0 d_lo)
  let s_lo := Gen.outside.Packet.div (α := α) residual d_hi
  let z := Gen.outside.Packet.mul (α := α) s0 s0
  let mut q := k (Rs.idx (Gen.fmath.ATANH_TAIL (α := α) : (Array α)) (11 : Int))
  for coefficient in (Rs.slice (Gen.fmath.ATANH_TAIL (α := α) : (Array α)) (0 : Int) (11 : Int)).reverse do
    q := Gen.outside.Packet.mul_add (α := α) z q (k coefficient)
  let tail := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) s0) z) q
  let high_part := Gen.outside.Packet.mul (α := α) e (k (Gen.simd.math.LN2_HI (α := α) : α))
  let double_s := Gen.outside.Packet.add (α := α) s0 s0
  let sum := Gen.outside.Packet.add (α := α) high_part double_s
  let virtual_part := Gen.outside.Packet.sub (α := α) sum high_part
  let error := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.sub (α := α) high_part (Gen.outside.Packet.sub (α := α) sum virtual_part)) (Gen.outside.Packet.sub (α := α) double_s virtual_part)
  let low := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.add (α := α) error (Gen.outside.Packet.add (α := α) (Gen.outside.Packet.add (α := α) s_lo s_lo) tail)) (Gen.outside.Packet.mul (α := α) e (k (Gen.simd.math.LN2_LO (α := α) : α)))
  let hi := Gen.outside.Packet.add (α := α) sum low
  let lo := Gen.outside.Packet.sub (α := α) low (Gen.outside.Packet.sub (α := α) hi sum)
  return (hi, lo)

@[nospecialize] def Gen.simd.math.sinh_series {α : Type} [Num α] (a : (Gen.outside.Packet α)) : (Gen.outside.Packet α) := Id.run do
  let k := fun value => Gen.outside.Packet.splat_like (α := α) a value
  let z := Gen.outside.Packet.mul (α := α) a a
  let mut p := k (Rs.idx (Gen.fmath.SINH_COEFFS (α := α) : (Array α)) (7 : Int))
  for coefficient in (Rs.slice (Gen.fmath.SINH_COEFFS (α := α) : (Array α)) (0 : Int) (7 : Int)).reverse do
    p := Gen.outside.Packet.mul_add (α := α) z p (k coefficient)
  return Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.mul (α := α) a z) p a

end ProjModel
