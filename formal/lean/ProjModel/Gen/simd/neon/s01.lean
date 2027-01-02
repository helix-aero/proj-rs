-- Written by formal/extract from src/simd/neon.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.neon.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.simd.neon.Neon where
  f0 : Gen.outside.Neon
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.simd.neon.Neon.detect {α : Type} [Num α] : (Option Gen.simd.neon.Neon) :=
  Option.map Gen.simd.neon.Neon.mk (Gen.outside.Neon.try_new (α := α))

structure Gen.simd.neon.Mask (α : Type) where
  low : (Gen.outside.Register α)
  high : (Gen.outside.Register α)
  simd : Gen.outside.Neon
deriving Inhabited

@[nospecialize] def Gen.simd.neon.Mask.all {α : Type} [Num α] (self : (Gen.simd.neon.Mask α)) : Bool :=
  (let neon := self.simd.neon; let both := Gen.outside.Instructions.vandq_u64 (α := α) neon self.low self.high; (decide ((Gen.outside.Instructions.vgetq_lane_u64 (α := α) neon both (0 : Int)) = ((2 ^ 64 - 1) : Int))) && (decide ((Gen.outside.Instructions.vgetq_lane_u64 (α := α) neon both (1 : Int)) = ((2 ^ 64 - 1) : Int))))

@[nospecialize] def Gen.simd.neon.Mask.with' {α : Type} [Num α] (self : (Gen.simd.neon.Mask α)) (low : (Gen.outside.Register α)) (high : (Gen.outside.Register α)) : (Gen.simd.neon.Mask α) :=
  ({ low := low, high := high, simd := self.simd } : (Gen.simd.neon.Mask α))

@[nospecialize] def Gen.simd.neon.Mask.and {α : Type} [Num α] (self : (Gen.simd.neon.Mask α)) (other : (Gen.simd.neon.Mask α)) : (Gen.simd.neon.Mask α) :=
  Gen.simd.neon.Mask.with' (α := α) self (Gen.outside.Instructions.vandq_u64 (α := α) self.simd.neon self.low other.low) (Gen.outside.Instructions.vandq_u64 (α := α) self.simd.neon self.high other.high)

@[nospecialize] def Gen.simd.neon.Mask.any {α : Type} [Num α] (self : (Gen.simd.neon.Mask α)) : Bool :=
  (let neon := self.simd.neon; let either := Gen.outside.Instructions.vorrq_u64 (α := α) neon self.low self.high; decide ((Rs.bitOr (Gen.outside.Instructions.vgetq_lane_u64 (α := α) neon either (0 : Int)) (Gen.outside.Instructions.vgetq_lane_u64 (α := α) neon either (1 : Int))) ≠ (0 : Int)))

@[nospecialize] def Gen.simd.neon.Mask.bits {α : Type} [Num α] (self : (Gen.simd.neon.Mask α)) : Int :=
  (let neon := self.simd.neon; let low := Gen.outside.Instructions.vshrq_n_u64 (α := α) neon self.low (63 : Int); let high := Gen.outside.Instructions.vshrq_n_u64 (α := α) neon self.high (63 : Int); let bits := Rs.bitOr (Rs.bitOr (Rs.bitOr (Gen.outside.Instructions.vgetq_lane_u64 (α := α) neon low (0 : Int)) (Rs.shl (Gen.outside.Instructions.vgetq_lane_u64 (α := α) neon low (1 : Int)) (1 : Int))) (Rs.shl (Gen.outside.Instructions.vgetq_lane_u64 (α := α) neon high (0 : Int)) (2 : Int))) (Rs.shl (Gen.outside.Instructions.vgetq_lane_u64 (α := α) neon high (1 : Int)) (3 : Int)); (if 0 ≤ bits ∧ bits ≤ (2 ^ 32 - 1) then Except.ok bits else Except.error ()).toOption.getD (0 : Int))

@[nospecialize] def Gen.simd.neon.Mask.not {α : Type} [Num α] (self : (Gen.simd.neon.Mask α)) : (Gen.simd.neon.Mask α) :=
  (let neon := self.simd.neon; let ones := Gen.outside.Instructions.vdupq_n_u64 (α := α) neon ((2 ^ 64 - 1) : Int); Gen.simd.neon.Mask.with' (α := α) self (Gen.outside.Instructions.veorq_u64 (α := α) neon self.low ones) (Gen.outside.Instructions.veorq_u64 (α := α) neon self.high ones))

@[nospecialize] def Gen.simd.neon.Mask.or {α : Type} [Num α] (self : (Gen.simd.neon.Mask α)) (other : (Gen.simd.neon.Mask α)) : (Gen.simd.neon.Mask α) :=
  Gen.simd.neon.Mask.with' (α := α) self (Gen.outside.Instructions.vorrq_u64 (α := α) self.simd.neon self.low other.low) (Gen.outside.Instructions.vorrq_u64 (α := α) self.simd.neon self.high other.high)

@[nospecialize] def Gen.simd.neon.Neon.vectorize {α : Type} [Num α] {Output' : Type} [Inhabited Output'] (self : Gen.simd.neon.Neon) (f : (Unit → Output')) : Output' :=
  f ()

structure Gen.simd.neon.V4 (α : Type) where
  low : (Gen.outside.Register α)
  high : (Gen.outside.Register α)
  simd : Gen.outside.Neon
deriving Inhabited

@[nospecialize] def Gen.simd.neon.V4.with' {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (low : (Gen.outside.Register α)) (high : (Gen.outside.Register α)) : (Gen.simd.neon.V4 α) :=
  ({ low := low, high := high, simd := self.simd } : (Gen.simd.neon.V4 α))

@[nospecialize] def Gen.simd.neon.V4.abs {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vabsq_f64 (α := α) self.simd.neon self.low) (Gen.outside.Instructions.vabsq_f64 (α := α) self.simd.neon self.high)

@[nospecialize] def Gen.simd.neon.V4.add {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (rhs : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vaddq_f64 (α := α) self.simd.neon self.low rhs.low) (Gen.outside.Instructions.vaddq_f64 (α := α) self.simd.neon self.high rhs.high)

@[nospecialize] def Gen.simd.neon.V4.copysign {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (sign : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  (let neon := self.simd.neon; let sign_bit := Gen.outside.Instructions.vdupq_n_u64 (α := α) neon (Gen.simd.neon.SIGN_BIT (α := α) : Int); Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vbslq_f64 (α := α) neon sign_bit sign.low self.low) (Gen.outside.Instructions.vbslq_f64 (α := α) neon sign_bit sign.high self.high))

@[nospecialize] def Gen.simd.neon.V4.div {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (rhs : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vdivq_f64 (α := α) self.simd.neon self.low rhs.low) (Gen.outside.Instructions.vdivq_f64 (α := α) self.simd.neon self.high rhs.high)

@[nospecialize] def Gen.simd.neon.V4.mask {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (low : (Gen.outside.Register α)) (high : (Gen.outside.Register α)) : (Gen.simd.neon.Mask α) :=
  ({ low := low, high := high, simd := self.simd } : (Gen.simd.neon.Mask α))

@[nospecialize] def Gen.simd.neon.V4.eq {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (other : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.Mask α) :=
  Gen.simd.neon.V4.mask (α := α) self (Gen.outside.Instructions.vceqq_f64 (α := α) self.simd.neon self.low other.low) (Gen.outside.Instructions.vceqq_f64 (α := α) self.simd.neon self.high other.high)

@[nospecialize] def Gen.simd.neon.V4.floor {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vrndmq_f64 (α := α) self.simd.neon self.low) (Gen.outside.Instructions.vrndmq_f64 (α := α) self.simd.neon self.high)

@[nospecialize] def Gen.simd.neon.V4.ge {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (other : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.Mask α) :=
  Gen.simd.neon.V4.mask (α := α) self (Gen.outside.Instructions.vcgeq_f64 (α := α) self.simd.neon self.low other.low) (Gen.outside.Instructions.vcgeq_f64 (α := α) self.simd.neon self.high other.high)

@[nospecialize] def Gen.simd.neon.V4.gt {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (other : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.Mask α) :=
  Gen.simd.neon.V4.mask (α := α) self (Gen.outside.Instructions.vcgtq_f64 (α := α) self.simd.neon self.low other.low) (Gen.outside.Instructions.vcgtq_f64 (α := α) self.simd.neon self.high other.high)

@[nospecialize] def Gen.simd.neon.V4.integer_bits {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : ((Gen.outside.Register α) × (Gen.outside.Register α)) :=
  (Gen.outside.Instructions.vcvtq_s64_f64 (α := α) self.simd.neon self.low, Gen.outside.Instructions.vcvtq_s64_f64 (α := α) self.simd.neon self.high)

@[nospecialize] def Gen.simd.neon.V4.integer_bit_mask {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (SHIFT : Int) : (Gen.simd.neon.Mask α) :=
  (let neon := self.simd.neon; let (low, high) := Gen.simd.neon.V4.integer_bits (α := α) self; let low'1 := Gen.outside.Instructions.vshrq_n_s64 (α := α) neon (Gen.outside.Instructions.vshlq_n_s64 (α := α) neon low SHIFT) (63 : Int); let high'2 := Gen.outside.Instructions.vshrq_n_s64 (α := α) neon (Gen.outside.Instructions.vshlq_n_s64 (α := α) neon high SHIFT) (63 : Int); Gen.simd.neon.V4.mask (α := α) self low'1 high'2)

@[nospecialize] def Gen.simd.neon.V4.le {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (other : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.Mask α) :=
  Gen.simd.neon.V4.mask (α := α) self (Gen.outside.Instructions.vcleq_f64 (α := α) self.simd.neon self.low other.low) (Gen.outside.Instructions.vcleq_f64 (α := α) self.simd.neon self.high other.high)

@[nospecialize] def Gen.simd.neon.V4.splat_like {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (value : α) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vdupq_n_f64 (α := α) self.simd.neon value) (Gen.outside.Instructions.vdupq_n_f64 (α := α) self.simd.neon value)

@[nospecialize] def Gen.simd.neon.V4.is_finite {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.Mask α) :=
  (let largest := Gen.simd.neon.V4.splat_like (α := α) self (1.7976931348623157e308 : α); Gen.simd.neon.V4.le (α := α) (Gen.simd.neon.V4.abs (α := α) self) largest)

@[nospecialize] def Gen.simd.neon.V4.load {α : Type} [Num α] (tok : Gen.simd.neon.Neon) (lanes : (Array α)) : (Gen.simd.neon.V4 α) := Id.run do
  let t'1 := lanes
  let a := Rs.idx t'1 0
  let b := Rs.idx t'1 1
  let c := Rs.idx t'1 2
  let d := Rs.idx t'1 3
  return ({ low := Gen.outside.Register.of (α := α) #[a, b], high := Gen.outside.Register.of (α := α) #[c, d], simd := tok.f0 } : (Gen.simd.neon.V4 α))

@[nospecialize] def Gen.simd.neon.V4.lt {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (other : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.Mask α) :=
  Gen.simd.neon.V4.mask (α := α) self (Gen.outside.Instructions.vcltq_f64 (α := α) self.simd.neon self.low other.low) (Gen.outside.Instructions.vcltq_f64 (α := α) self.simd.neon self.high other.high)

@[nospecialize] def Gen.simd.neon.V4.select {α : Type} [Num α] (mask : (Gen.simd.neon.Mask α)) (if_true : (Gen.simd.neon.V4 α)) (if_false : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  (let neon := mask.simd.neon; Gen.simd.neon.V4.with' (α := α) if_true (Gen.outside.Instructions.vbslq_f64 (α := α) neon mask.low if_true.low if_false.low) (Gen.outside.Instructions.vbslq_f64 (α := α) neon mask.high if_true.high if_false.high))

@[nospecialize] def Gen.simd.neon.V4.max' {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (other : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  (Gen.simd.neon.V4.select (α := α)) (Gen.simd.neon.V4.gt (α := α) self other) self other

@[nospecialize] def Gen.simd.neon.V4.min' {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (other : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  (Gen.simd.neon.V4.select (α := α)) (Gen.simd.neon.V4.lt (α := α) self other) self other

@[nospecialize] def Gen.simd.neon.V4.mul {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (rhs : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vmulq_f64 (α := α) self.simd.neon self.low rhs.low) (Gen.outside.Instructions.vmulq_f64 (α := α) self.simd.neon self.high rhs.high)

@[nospecialize] def Gen.simd.neon.V4.mul_add {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (a : (Gen.simd.neon.V4 α)) (b : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  (let neon := self.simd.neon; Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vfmaq_f64 (α := α) neon b.low self.low a.low) (Gen.outside.Instructions.vfmaq_f64 (α := α) neon b.high self.high a.high))

@[nospecialize] def Gen.simd.neon.V4.neg {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vnegq_f64 (α := α) self.simd.neon self.low) (Gen.outside.Instructions.vnegq_f64 (α := α) self.simd.neon self.high)

@[nospecialize] def Gen.simd.neon.V4.pow2 {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  (let neon := self.simd.neon; let (low, high) := Gen.simd.neon.V4.integer_bits (α := α) self; let bias := Gen.outside.Instructions.vdupq_n_s64 (α := α) neon (1023 : Int); let low'1 := Gen.outside.Instructions.vshlq_n_s64 (α := α) neon (Gen.outside.Instructions.vaddq_s64 (α := α) neon low bias) (52 : Int); let high'2 := Gen.outside.Instructions.vshlq_n_s64 (α := α) neon (Gen.outside.Instructions.vaddq_s64 (α := α) neon high bias) (52 : Int); Gen.simd.neon.V4.with' (α := α) self low'1 high'2)

@[nospecialize] def Gen.simd.neon.V4.reload {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (lanes : (Array α)) : (Gen.simd.neon.V4 α) := Id.run do
  let t'1 := lanes
  let a := Rs.idx t'1 0
  let b := Rs.idx t'1 1
  let c := Rs.idx t'1 2
  let d := Rs.idx t'1 3
  return Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Register.of (α := α) #[a, b]) (Gen.outside.Register.of (α := α) #[c, d])

@[nospecialize] def Gen.simd.neon.V4.round {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vrndnq_f64 (α := α) self.simd.neon self.low) (Gen.outside.Instructions.vrndnq_f64 (α := α) self.simd.neon self.high)

@[nospecialize] def Gen.simd.neon.V4.sub {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (rhs : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vsubq_f64 (α := α) self.simd.neon self.low rhs.low) (Gen.outside.Instructions.vsubq_f64 (α := α) self.simd.neon self.high rhs.high)

@[nospecialize] def Gen.simd.neon.V4.scale_pow2 {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (k : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  (let half := Gen.simd.neon.V4.round (α := α) (Gen.simd.neon.V4.mul (α := α) k (Gen.simd.neon.V4.splat_like (α := α) self (0.5 : α))); Gen.simd.neon.V4.mul (α := α) (Gen.simd.neon.V4.mul (α := α) self (Gen.simd.neon.V4.pow2 (α := α) half)) (Gen.simd.neon.V4.pow2 (α := α) (Gen.simd.neon.V4.sub (α := α) k half)))

@[nospecialize] def Gen.simd.neon.V4.sign_mask {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.Mask α) :=
  (let neon := self.simd.neon; let zero := Gen.outside.Instructions.vdupq_n_s64 (α := α) neon (0 : Int); let low := self.low; let high := self.high; Gen.simd.neon.V4.mask (α := α) self (Gen.outside.Instructions.vcltq_s64 (α := α) neon low zero) (Gen.outside.Instructions.vcltq_s64 (α := α) neon high zero))

@[nospecialize] def Gen.simd.neon.V4.splat {α : Type} [Num α] (tok : Gen.simd.neon.Neon) (value : α) : (Gen.simd.neon.V4 α) :=
  ({ low := Gen.outside.Instructions.vdupq_n_f64 (α := α) tok.f0.neon value, high := Gen.outside.Instructions.vdupq_n_f64 (α := α) tok.f0.neon value, simd := tok.f0 } : (Gen.simd.neon.V4 α))

@[nospecialize] def Gen.simd.neon.V4.split_exponent {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : ((Gen.simd.neon.V4 α) × (Gen.simd.neon.V4 α)) :=
  (let neon := self.simd.neon; let mantissa_mask := Gen.outside.Instructions.vdupq_n_u64 (α := α) neon (Gen.simd.neon.MANTISSA_BITS (α := α) : Int); let one_bits := Gen.outside.Instructions.vdupq_n_u64 (α := α) neon (Gen.simd.neon.ONE_BITS (α := α) : Int); let bias := Gen.outside.Instructions.vdupq_n_s64 (α := α) neon (1023 : Int); let half := fun (lanes : (Gen.outside.Register α)) => (let bits := lanes; let exponent_field := Gen.outside.Instructions.vshrq_n_u64 (α := α) neon bits (52 : Int); let mantissa := Gen.outside.Instructions.vorrq_u64 (α := α) neon (Gen.outside.Instructions.vandq_u64 (α := α) neon bits mantissa_mask) one_bits; let exponent := Gen.outside.Instructions.vsubq_s64 (α := α) neon exponent_field bias; (mantissa, Gen.outside.Instructions.vcvtq_f64_s64 (α := α) neon exponent)); let (mantissa_low, exponent_low) := half self.low; let (mantissa_high, exponent_high) := half self.high; (Gen.simd.neon.V4.with' (α := α) self mantissa_low mantissa_high, Gen.simd.neon.V4.with' (α := α) self exponent_low exponent_high))

@[nospecialize] def Gen.simd.neon.V4.sqrt {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Gen.simd.neon.V4 α) :=
  Gen.simd.neon.V4.with' (α := α) self (Gen.outside.Instructions.vsqrtq_f64 (α := α) self.simd.neon self.low) (Gen.outside.Instructions.vsqrtq_f64 (α := α) self.simd.neon self.high)

@[nospecialize] def Gen.simd.neon.V4.store {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) (lanes : (Array α)) : (Array α) := Id.run do
  let mut lanes := lanes
  let low := Gen.outside.Register.numbers (α := α) self.low
  let high := Gen.outside.Register.numbers (α := α) self.high
  lanes := #[Rs.idx low (0 : Int), Rs.idx low (1 : Int), Rs.idx high (0 : Int), Rs.idx high (1 : Int)]
  return lanes

@[nospecialize] def Gen.simd.neon.V4.to_array {α : Type} [Num α] (self : (Gen.simd.neon.V4 α)) : (Array α) := Id.run do
  let mut lanes := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
  let t'2 := Gen.simd.neon.V4.store (α := α) self lanes
  lanes := t'2
  return lanes

@[nospecialize] def Gen.simd.neon.V4.zero {α : Type} [Num α] (tok : Gen.simd.neon.Neon) : (Gen.simd.neon.V4 α) :=
  (Gen.simd.neon.V4.splat (α := α)) tok (0.0 : α)

end ProjModel
