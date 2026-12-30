-- Written by formal/extract from src/simd/v4.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.simd.v4.Avx2 where
  f0 : Gen.outside.V3
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.simd.v4.Avx2.detect {α : Type} [Num α] : (Option Gen.simd.v4.Avx2) :=
  Option.map Gen.simd.v4.Avx2.mk (Gen.outside.V3.try_new (α := α))

@[nospecialize] def Gen.simd.v4.Avx2.vectorize {α : Type} [Num α] {Output' : Type} [Inhabited Output'] (self : Gen.simd.v4.Avx2) (f : (Unit → Output')) : Output' :=
  (Gen.outside.V3.vectorize (α := α) self.f0 f : Output')

structure Gen.simd.v4.Mask (α : Type) where
  lanes : (Gen.outside.Register α)
  simd : Gen.outside.V3
deriving Inhabited

@[nospecialize] def Gen.simd.v4.Mask.all {α : Type} [Num α] (self : (Gen.simd.v4.Mask α)) : Bool :=
  decide ((Gen.outside.Instructions.u_mm256_movemask_pd (α := α) self.simd.avx self.lanes) = (15 : Int))

@[nospecialize] def Gen.simd.v4.Mask.with' {α : Type} [Num α] (self : (Gen.simd.v4.Mask α)) (lanes : (Gen.outside.Register α)) : (Gen.simd.v4.Mask α) :=
  ({ lanes := lanes, simd := self.simd } : (Gen.simd.v4.Mask α))

@[nospecialize] def Gen.simd.v4.Mask.and {α : Type} [Num α] (self : (Gen.simd.v4.Mask α)) (other : (Gen.simd.v4.Mask α)) : (Gen.simd.v4.Mask α) :=
  Gen.simd.v4.Mask.with' (α := α) self (Gen.outside.Instructions.u_mm256_and_pd (α := α) self.simd.avx self.lanes other.lanes)

@[nospecialize] def Gen.simd.v4.Mask.any {α : Type} [Num α] (self : (Gen.simd.v4.Mask α)) : Bool :=
  decide ((Gen.outside.Instructions.u_mm256_movemask_pd (α := α) self.simd.avx self.lanes) ≠ (0 : Int))

@[nospecialize] def Gen.simd.v4.Mask.bits {α : Type} [Num α] (self : (Gen.simd.v4.Mask α)) : Int :=
  (let bits := Gen.outside.Instructions.u_mm256_movemask_pd (α := α) self.simd.avx self.lanes; (if 0 ≤ bits ∧ bits ≤ (2 ^ 32 - 1) then Except.ok bits else Except.error ()).toOption.getD (0 : Int))

@[nospecialize] def Gen.simd.v4.Mask.not {α : Type} [Num α] (self : (Gen.simd.v4.Mask α)) : (Gen.simd.v4.Mask α) :=
  (let avx := self.simd.avx; let zero := Gen.outside.Instructions.u_mm256_setzero_pd (α := α) avx; let ones := Gen.outside.Instructions.u_mm256_cmp_pd (α := α) avx zero zero (Gen.outside.u_CMP_TRUE_UQ (α := α) : Int); Gen.simd.v4.Mask.with' (α := α) self (Gen.outside.Instructions.u_mm256_xor_pd (α := α) avx self.lanes ones))

@[nospecialize] def Gen.simd.v4.Mask.or {α : Type} [Num α] (self : (Gen.simd.v4.Mask α)) (other : (Gen.simd.v4.Mask α)) : (Gen.simd.v4.Mask α) :=
  Gen.simd.v4.Mask.with' (α := α) self (Gen.outside.Instructions.u_mm256_or_pd (α := α) self.simd.avx self.lanes other.lanes)

structure Gen.simd.v4.V4 (α : Type) where
  lanes : (Gen.outside.Register α)
  simd : Gen.outside.V3
deriving Inhabited

@[nospecialize] def Gen.simd.v4.V4.with' {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (lanes : (Gen.outside.Register α)) : (Gen.simd.v4.V4 α) :=
  ({ lanes := lanes, simd := self.simd } : (Gen.simd.v4.V4 α))

@[nospecialize] def Gen.simd.v4.V4.abs {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  (let sign := Gen.outside.Instructions.u_mm256_castsi256_pd (α := α) self.simd.avx (Gen.outside.Instructions.u_mm256_set1_epi64x (α := α) self.simd.avx ((-(2 ^ 63)) : Int)); Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_andnot_pd (α := α) self.simd.avx sign self.lanes))

@[nospecialize] def Gen.simd.v4.V4.add {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (rhs : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_add_pd (α := α) self.simd.avx self.lanes rhs.lanes)

@[nospecialize] def Gen.simd.v4.V4.copysign {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (sign : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  (let avx := self.simd.avx; let sign_bit := Gen.outside.Instructions.u_mm256_castsi256_pd (α := α) avx (Gen.outside.Instructions.u_mm256_set1_epi64x (α := α) avx ((-(2 ^ 63)) : Int)); let magnitude := Gen.outside.Instructions.u_mm256_andnot_pd (α := α) avx sign_bit self.lanes; let sign_only := Gen.outside.Instructions.u_mm256_and_pd (α := α) avx sign_bit sign.lanes; Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_or_pd (α := α) avx magnitude sign_only))

@[nospecialize] def Gen.simd.v4.V4.div {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (rhs : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_div_pd (α := α) self.simd.avx self.lanes rhs.lanes)

@[nospecialize] def Gen.simd.v4.V4.mask {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (lanes : (Gen.outside.Register α)) : (Gen.simd.v4.Mask α) :=
  ({ lanes := lanes, simd := self.simd } : (Gen.simd.v4.Mask α))

@[nospecialize] def Gen.simd.v4.V4.eq {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (other : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.Mask α) :=
  Gen.simd.v4.V4.mask (α := α) self (Gen.outside.Instructions.u_mm256_cmp_pd (α := α) self.simd.avx self.lanes other.lanes (Gen.outside.u_CMP_EQ_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v4.V4.floor {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_floor_pd (α := α) self.simd.avx self.lanes)

@[nospecialize] def Gen.simd.v4.V4.ge {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (other : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.Mask α) :=
  Gen.simd.v4.V4.mask (α := α) self (Gen.outside.Instructions.u_mm256_cmp_pd (α := α) self.simd.avx self.lanes other.lanes (Gen.outside.u_CMP_GE_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v4.V4.gt {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (other : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.Mask α) :=
  Gen.simd.v4.V4.mask (α := α) self (Gen.outside.Instructions.u_mm256_cmp_pd (α := α) self.simd.avx self.lanes other.lanes (Gen.outside.u_CMP_GT_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v4.V4.splat_like {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (value : α) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_set1_pd (α := α) self.simd.avx value)

@[nospecialize] def Gen.simd.v4.V4.integer_bits {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.outside.Register α) :=
  (let shifter := Gen.simd.v4.V4.splat_like (α := α) self (6755399441055744.0 : α); let sum := Gen.simd.v4.V4.add (α := α) self shifter; let sum_bits := Gen.outside.Instructions.u_mm256_castpd_si256 (α := α) self.simd.avx sum.lanes; let shifter_bits := Gen.outside.Instructions.u_mm256_castpd_si256 (α := α) self.simd.avx shifter.lanes; Gen.outside.Instructions.u_mm256_sub_epi64 (α := α) self.simd.avx2 sum_bits shifter_bits)

@[nospecialize] def Gen.simd.v4.V4.integer_bit_mask {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (SHIFT : Int) : (Gen.simd.v4.Mask α) :=
  (let bits := Gen.simd.v4.V4.integer_bits (α := α) self; let moved := Gen.outside.Instructions.u_mm256_slli_epi64 (α := α) self.simd.avx2 bits SHIFT; Gen.simd.v4.V4.mask (α := α) self (Gen.outside.Instructions.u_mm256_castsi256_pd (α := α) self.simd.avx moved))

@[nospecialize] def Gen.simd.v4.V4.le {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (other : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.Mask α) :=
  Gen.simd.v4.V4.mask (α := α) self (Gen.outside.Instructions.u_mm256_cmp_pd (α := α) self.simd.avx self.lanes other.lanes (Gen.outside.u_CMP_LE_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v4.V4.is_finite {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.Mask α) :=
  (let largest := Gen.simd.v4.V4.splat_like (α := α) self (1.7976931348623157e308 : α); Gen.simd.v4.V4.le (α := α) (Gen.simd.v4.V4.abs (α := α) self) largest)

@[nospecialize] def Gen.simd.v4.V4.load {α : Type} [Num α] (tok : Gen.simd.v4.Avx2) (lanes : (Array α)) : (Gen.simd.v4.V4 α) :=
  ({ lanes := Gen.outside.Register.of (α := α) lanes, simd := tok.f0 } : (Gen.simd.v4.V4 α))

@[nospecialize] def Gen.simd.v4.V4.lt {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (other : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.Mask α) :=
  Gen.simd.v4.V4.mask (α := α) self (Gen.outside.Instructions.u_mm256_cmp_pd (α := α) self.simd.avx self.lanes other.lanes (Gen.outside.u_CMP_LT_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v4.V4.max' {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (other : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_max_pd (α := α) self.simd.avx self.lanes other.lanes)

@[nospecialize] def Gen.simd.v4.V4.min' {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (other : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_min_pd (α := α) self.simd.avx self.lanes other.lanes)

@[nospecialize] def Gen.simd.v4.V4.mul {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (rhs : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_mul_pd (α := α) self.simd.avx self.lanes rhs.lanes)

@[nospecialize] def Gen.simd.v4.V4.mul_add {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (a : (Gen.simd.v4.V4 α)) (b : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_fmadd_pd (α := α) self.simd.fma self.lanes a.lanes b.lanes)

@[nospecialize] def Gen.simd.v4.V4.neg {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  (let sign := Gen.outside.Instructions.u_mm256_castsi256_pd (α := α) self.simd.avx (Gen.outside.Instructions.u_mm256_set1_epi64x (α := α) self.simd.avx ((-(2 ^ 63)) : Int)); Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_xor_pd (α := α) self.simd.avx self.lanes sign))

@[nospecialize] def Gen.simd.v4.V4.pow2 {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  (let bits := Gen.simd.v4.V4.integer_bits (α := α) self; let bias := Gen.outside.Instructions.u_mm256_set1_epi64x (α := α) self.simd.avx (1023 : Int); let biased := Gen.outside.Instructions.u_mm256_add_epi64 (α := α) self.simd.avx2 bits bias; let shifted := Gen.outside.Instructions.u_mm256_slli_epi64 (α := α) self.simd.avx2 biased (52 : Int); Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_castsi256_pd (α := α) self.simd.avx shifted))

@[nospecialize] def Gen.simd.v4.V4.reload {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (lanes : (Array α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Register.of (α := α) lanes)

@[nospecialize] def Gen.simd.v4.V4.round {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_round_pd (α := α) self.simd.avx self.lanes (Rs.bitOr (Gen.outside.u_MM_FROUND_TO_NEAREST_INT (α := α) : Int) (Gen.outside.u_MM_FROUND_NO_EXC (α := α) : Int)))

@[nospecialize] def Gen.simd.v4.V4.sub {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (rhs : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_sub_pd (α := α) self.simd.avx self.lanes rhs.lanes)

@[nospecialize] def Gen.simd.v4.V4.scale_pow2 {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (k : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  (let half := Gen.simd.v4.V4.round (α := α) (Gen.simd.v4.V4.mul (α := α) k (Gen.simd.v4.V4.splat_like (α := α) self (0.5 : α))); Gen.simd.v4.V4.mul (α := α) (Gen.simd.v4.V4.mul (α := α) self (Gen.simd.v4.V4.pow2 (α := α) half)) (Gen.simd.v4.V4.pow2 (α := α) (Gen.simd.v4.V4.sub (α := α) k half)))

@[nospecialize] def Gen.simd.v4.V4.select {α : Type} [Num α] (mask : (Gen.simd.v4.Mask α)) (if_true : (Gen.simd.v4.V4 α)) (if_false : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) if_true (Gen.outside.Instructions.u_mm256_blendv_pd (α := α) mask.simd.avx if_false.lanes if_true.lanes mask.lanes)

@[nospecialize] def Gen.simd.v4.V4.sign_mask {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.Mask α) :=
  Gen.simd.v4.V4.mask (α := α) self self.lanes

@[nospecialize] def Gen.simd.v4.V4.splat {α : Type} [Num α] (tok : Gen.simd.v4.Avx2) (value : α) : (Gen.simd.v4.V4 α) :=
  ({ lanes := Gen.outside.Instructions.u_mm256_set1_pd (α := α) tok.f0.avx value, simd := tok.f0 } : (Gen.simd.v4.V4 α))

@[nospecialize] def Gen.simd.v4.V4.split_exponent {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : ((Gen.simd.v4.V4 α) × (Gen.simd.v4.V4 α)) :=
  (let (avx, avx2) := (self.simd.avx, self.simd.avx2); let bits := Gen.outside.Instructions.u_mm256_castpd_si256 (α := α) avx self.lanes; let exponent_field := Gen.outside.Instructions.u_mm256_srli_epi64 (α := α) avx2 bits (52 : Int); let mantissa_mask := Gen.outside.Instructions.u_mm256_set1_epi64x (α := α) avx (4503599627370495 : Int); let mantissa := Gen.outside.Instructions.u_mm256_and_si256 (α := α) avx2 bits mantissa_mask; let one_bits := Gen.outside.Instructions.u_mm256_set1_epi64x (α := α) avx (4607182418800017408 : Int); let normalized := Gen.outside.Instructions.u_mm256_or_si256 (α := α) avx2 mantissa one_bits; let mantissa_value := Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_castsi256_pd (α := α) avx normalized); let bias := Gen.outside.Instructions.u_mm256_set1_epi64x (α := α) avx (1023 : Int); let exponent := Gen.outside.Instructions.u_mm256_sub_epi64 (α := α) avx2 exponent_field bias; let shifter := Gen.simd.v4.V4.splat_like (α := α) self (6755399441055744.0 : α); let shifter_bits := Gen.outside.Instructions.u_mm256_castpd_si256 (α := α) avx shifter.lanes; let summed := Gen.outside.Instructions.u_mm256_add_epi64 (α := α) avx2 shifter_bits exponent; let exponent_value := Gen.simd.v4.V4.sub (α := α) (Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_castsi256_pd (α := α) avx summed)) shifter; (mantissa_value, exponent_value))

@[nospecialize] def Gen.simd.v4.V4.sqrt {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Gen.simd.v4.V4 α) :=
  Gen.simd.v4.V4.with' (α := α) self (Gen.outside.Instructions.u_mm256_sqrt_pd (α := α) self.simd.avx self.lanes)

@[nospecialize] def Gen.simd.v4.V4.store {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) (lanes : (Array α)) : (Array α) := Id.run do
  let mut lanes := lanes
  lanes := Gen.outside.Register.numbers (α := α) self.lanes
  return lanes

@[nospecialize] def Gen.simd.v4.V4.to_array {α : Type} [Num α] (self : (Gen.simd.v4.V4 α)) : (Array α) := Id.run do
  let mut lanes := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
  let t'2 := Gen.simd.v4.V4.store (α := α) self lanes
  lanes := t'2
  return lanes

@[nospecialize] def Gen.simd.v4.V4.zero {α : Type} [Num α] (tok : Gen.simd.v4.Avx2) : (Gen.simd.v4.V4 α) :=
  ({ lanes := Gen.outside.Instructions.u_mm256_setzero_pd (α := α) tok.f0.avx, simd := tok.f0 } : (Gen.simd.v4.V4 α))

end ProjModel
