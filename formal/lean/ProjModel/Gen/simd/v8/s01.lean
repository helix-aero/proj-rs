-- Written by formal/extract from src/simd/v8.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.simd.v8.Avx512 where
  f0 : Gen.outside.V4
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.simd.v8.Avx512.detect {α : Type} [Num α] : (Option Gen.simd.v8.Avx512) :=
  Option.map Gen.simd.v8.Avx512.mk (Gen.outside.V4.try_new (α := α))

@[nospecialize] def Gen.simd.v8.Avx512.vectorize {α : Type} [Num α] {Output' : Type} [Inhabited Output'] (self : Gen.simd.v8.Avx512) (f : (Unit → Output')) : Output' :=
  (Gen.outside.V4.vectorize (α := α) self.f0 f : Output')

structure Gen.simd.v8.Mask where
  lanes : Int
  simd : Gen.outside.V4
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.simd.v8.Mask.all {α : Type} [Num α] (self : Gen.simd.v8.Mask) : Bool :=
  decide (self.lanes = (255 : Int))

@[nospecialize] def Gen.simd.v8.Mask.with' {α : Type} [Num α] (self : Gen.simd.v8.Mask) (lanes : Int) : Gen.simd.v8.Mask :=
  ({ lanes := lanes, simd := self.simd } : Gen.simd.v8.Mask)

@[nospecialize] def Gen.simd.v8.Mask.and {α : Type} [Num α] (self : Gen.simd.v8.Mask) (other : Gen.simd.v8.Mask) : Gen.simd.v8.Mask :=
  Gen.simd.v8.Mask.with' (α := α) self (Rs.bitAnd self.lanes other.lanes)

@[nospecialize] def Gen.simd.v8.Mask.any {α : Type} [Num α] (self : Gen.simd.v8.Mask) : Bool :=
  decide (self.lanes ≠ (0 : Int))

@[nospecialize] def Gen.simd.v8.Mask.bits {α : Type} [Num α] (self : Gen.simd.v8.Mask) : Int :=
  self.lanes

@[nospecialize] def Gen.simd.v8.Mask.not {α : Type} [Num α] (self : Gen.simd.v8.Mask) : Gen.simd.v8.Mask :=
  Gen.simd.v8.Mask.with' (α := α) self (2 ^ 8 - 1 - self.lanes)

@[nospecialize] def Gen.simd.v8.Mask.or {α : Type} [Num α] (self : Gen.simd.v8.Mask) (other : Gen.simd.v8.Mask) : Gen.simd.v8.Mask :=
  Gen.simd.v8.Mask.with' (α := α) self (Rs.bitOr self.lanes other.lanes)

structure Gen.simd.v8.V8 (α : Type) where
  lanes : (Gen.outside.Register α)
  simd : Gen.outside.V4
deriving Inhabited

@[nospecialize] def Gen.simd.v8.V8.with' {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (lanes : (Gen.outside.Register α)) : (Gen.simd.v8.V8 α) :=
  ({ lanes := lanes, simd := self.simd } : (Gen.simd.v8.V8 α))

@[nospecialize] def Gen.simd.v8.V8.abs {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  (let sign := Gen.outside.Instructions.u_mm512_castsi512_pd (α := α) self.simd.avx512f (Gen.outside.Instructions.u_mm512_set1_epi64 (α := α) self.simd.avx512f ((-(2 ^ 63)) : Int)); Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_andnot_pd (α := α) self.simd.avx512dq sign self.lanes))

@[nospecialize] def Gen.simd.v8.V8.add {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (rhs : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_add_pd (α := α) self.simd.avx512f self.lanes rhs.lanes)

@[nospecialize] def Gen.simd.v8.V8.copysign {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (sign : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  (let f := self.simd.avx512f; let dq := self.simd.avx512dq; let sign_bit := Gen.outside.Instructions.u_mm512_castsi512_pd (α := α) f (Gen.outside.Instructions.u_mm512_set1_epi64 (α := α) f ((-(2 ^ 63)) : Int)); let magnitude := Gen.outside.Instructions.u_mm512_andnot_pd (α := α) dq sign_bit self.lanes; let sign_only := Gen.outside.Instructions.u_mm512_and_pd (α := α) dq sign_bit sign.lanes; Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_or_pd (α := α) dq magnitude sign_only))

@[nospecialize] def Gen.simd.v8.V8.div {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (rhs : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_div_pd (α := α) self.simd.avx512f self.lanes rhs.lanes)

@[nospecialize] def Gen.simd.v8.V8.mask {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (lanes : Int) : Gen.simd.v8.Mask :=
  ({ lanes := lanes, simd := self.simd } : Gen.simd.v8.Mask)

@[nospecialize] def Gen.simd.v8.V8.eq {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (other : (Gen.simd.v8.V8 α)) : Gen.simd.v8.Mask :=
  Gen.simd.v8.V8.mask (α := α) self (Gen.outside.Instructions.u_mm512_cmp_pd_mask (α := α) self.simd.avx512f self.lanes other.lanes (Gen.outside.u_CMP_EQ_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v8.V8.floor {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_roundscale_pd (α := α) self.simd.avx512f self.lanes (Gen.outside.u_MM_FROUND_TO_NEG_INF (α := α) : Int))

@[nospecialize] def Gen.simd.v8.V8.ge {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (other : (Gen.simd.v8.V8 α)) : Gen.simd.v8.Mask :=
  Gen.simd.v8.V8.mask (α := α) self (Gen.outside.Instructions.u_mm512_cmp_pd_mask (α := α) self.simd.avx512f self.lanes other.lanes (Gen.outside.u_CMP_GE_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v8.V8.gt {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (other : (Gen.simd.v8.V8 α)) : Gen.simd.v8.Mask :=
  Gen.simd.v8.V8.mask (α := α) self (Gen.outside.Instructions.u_mm512_cmp_pd_mask (α := α) self.simd.avx512f self.lanes other.lanes (Gen.outside.u_CMP_GT_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v8.V8.splat_like {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (value : α) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_set1_pd (α := α) self.simd.avx512f value)

@[nospecialize] def Gen.simd.v8.V8.integer_bits {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : (Gen.outside.Register α) :=
  (let f := self.simd.avx512f; let shifter := Gen.simd.v8.V8.splat_like (α := α) self (6755399441055744.0 : α); let sum := Gen.simd.v8.V8.add (α := α) self shifter; let sum_bits := Gen.outside.Instructions.u_mm512_castpd_si512 (α := α) f sum.lanes; let shifter_bits := Gen.outside.Instructions.u_mm512_castpd_si512 (α := α) f shifter.lanes; Gen.outside.Instructions.u_mm512_sub_epi64 (α := α) f sum_bits shifter_bits)

@[nospecialize] def Gen.simd.v8.V8.integer_bit_mask {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (SHIFT : Int) : Gen.simd.v8.Mask :=
  (let f := self.simd.avx512f; let dq := self.simd.avx512dq; let bits := Gen.simd.v8.V8.integer_bits (α := α) self; let count := Gen.outside.Instructions.u_mm_set1_epi64x (α := α) self.simd.sse2 SHIFT; let moved := Gen.outside.Instructions.u_mm512_sll_epi64 (α := α) f bits count; Gen.simd.v8.V8.mask (α := α) self (Gen.outside.Instructions.u_mm512_movepi64_mask (α := α) dq moved))

@[nospecialize] def Gen.simd.v8.V8.le {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (other : (Gen.simd.v8.V8 α)) : Gen.simd.v8.Mask :=
  Gen.simd.v8.V8.mask (α := α) self (Gen.outside.Instructions.u_mm512_cmp_pd_mask (α := α) self.simd.avx512f self.lanes other.lanes (Gen.outside.u_CMP_LE_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v8.V8.is_finite {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : Gen.simd.v8.Mask :=
  (let largest := Gen.simd.v8.V8.splat_like (α := α) self (1.7976931348623157e308 : α); Gen.simd.v8.V8.le (α := α) (Gen.simd.v8.V8.abs (α := α) self) largest)

@[nospecialize] def Gen.simd.v8.V8.load {α : Type} [Num α] (tok : Gen.simd.v8.Avx512) (lanes : (Array α)) : (Gen.simd.v8.V8 α) :=
  ({ lanes := Gen.outside.Register.of (α := α) lanes, simd := tok.f0 } : (Gen.simd.v8.V8 α))

@[nospecialize] def Gen.simd.v8.V8.lt {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (other : (Gen.simd.v8.V8 α)) : Gen.simd.v8.Mask :=
  Gen.simd.v8.V8.mask (α := α) self (Gen.outside.Instructions.u_mm512_cmp_pd_mask (α := α) self.simd.avx512f self.lanes other.lanes (Gen.outside.u_CMP_LT_OQ (α := α) : Int))

@[nospecialize] def Gen.simd.v8.V8.max' {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (other : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_max_pd (α := α) self.simd.avx512f self.lanes other.lanes)

@[nospecialize] def Gen.simd.v8.V8.min' {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (other : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_min_pd (α := α) self.simd.avx512f self.lanes other.lanes)

@[nospecialize] def Gen.simd.v8.V8.mul {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (rhs : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_mul_pd (α := α) self.simd.avx512f self.lanes rhs.lanes)

@[nospecialize] def Gen.simd.v8.V8.mul_add {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (a : (Gen.simd.v8.V8 α)) (b : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_fmadd_pd (α := α) self.simd.avx512f self.lanes a.lanes b.lanes)

@[nospecialize] def Gen.simd.v8.V8.neg {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  (let sign := Gen.outside.Instructions.u_mm512_castsi512_pd (α := α) self.simd.avx512f (Gen.outside.Instructions.u_mm512_set1_epi64 (α := α) self.simd.avx512f ((-(2 ^ 63)) : Int)); Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_xor_pd (α := α) self.simd.avx512dq self.lanes sign))

@[nospecialize] def Gen.simd.v8.V8.pow2 {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  (let f := self.simd.avx512f; let bits := Gen.simd.v8.V8.integer_bits (α := α) self; let bias := Gen.outside.Instructions.u_mm512_set1_epi64 (α := α) f (1023 : Int); let biased := Gen.outside.Instructions.u_mm512_add_epi64 (α := α) f bits bias; let shifted := Gen.outside.Instructions.u_mm512_slli_epi64 (α := α) f biased (52 : Int); Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_castsi512_pd (α := α) f shifted))

@[nospecialize] def Gen.simd.v8.V8.reload {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (lanes : (Array α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Register.of (α := α) lanes)

@[nospecialize] def Gen.simd.v8.V8.round {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_roundscale_pd (α := α) self.simd.avx512f self.lanes (Gen.outside.u_MM_FROUND_TO_NEAREST_INT (α := α) : Int))

@[nospecialize] def Gen.simd.v8.V8.sub {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (rhs : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_sub_pd (α := α) self.simd.avx512f self.lanes rhs.lanes)

@[nospecialize] def Gen.simd.v8.V8.scale_pow2 {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (k : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  (let half := Gen.simd.v8.V8.round (α := α) (Gen.simd.v8.V8.mul (α := α) k (Gen.simd.v8.V8.splat_like (α := α) self (0.5 : α))); Gen.simd.v8.V8.mul (α := α) (Gen.simd.v8.V8.mul (α := α) self (Gen.simd.v8.V8.pow2 (α := α) half)) (Gen.simd.v8.V8.pow2 (α := α) (Gen.simd.v8.V8.sub (α := α) k half)))

@[nospecialize] def Gen.simd.v8.V8.select {α : Type} [Num α] (mask : Gen.simd.v8.Mask) (if_true : (Gen.simd.v8.V8 α)) (if_false : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) if_true (Gen.outside.Instructions.u_mm512_mask_blend_pd (α := α) mask.simd.avx512f mask.lanes if_false.lanes if_true.lanes)

@[nospecialize] def Gen.simd.v8.V8.sign_mask {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : Gen.simd.v8.Mask :=
  (let f := self.simd.avx512f; let dq := self.simd.avx512dq; Gen.simd.v8.V8.mask (α := α) self (Gen.outside.Instructions.u_mm512_movepi64_mask (α := α) dq (Gen.outside.Instructions.u_mm512_castpd_si512 (α := α) f self.lanes)))

@[nospecialize] def Gen.simd.v8.V8.splat {α : Type} [Num α] (tok : Gen.simd.v8.Avx512) (value : α) : (Gen.simd.v8.V8 α) :=
  ({ lanes := Gen.outside.Instructions.u_mm512_set1_pd (α := α) tok.f0.avx512f value, simd := tok.f0 } : (Gen.simd.v8.V8 α))

@[nospecialize] def Gen.simd.v8.V8.split_exponent {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : ((Gen.simd.v8.V8 α) × (Gen.simd.v8.V8 α)) :=
  (let f := self.simd.avx512f; let bits := Gen.outside.Instructions.u_mm512_castpd_si512 (α := α) f self.lanes; let exponent_field := Gen.outside.Instructions.u_mm512_srli_epi64 (α := α) f bits (52 : Int); let mantissa_mask := Gen.outside.Instructions.u_mm512_set1_epi64 (α := α) f (4503599627370495 : Int); let mantissa := Gen.outside.Instructions.u_mm512_and_si512 (α := α) f bits mantissa_mask; let one_bits := Gen.outside.Instructions.u_mm512_set1_epi64 (α := α) f (4607182418800017408 : Int); let normalized := Gen.outside.Instructions.u_mm512_or_si512 (α := α) f mantissa one_bits; let mantissa_value := Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_castsi512_pd (α := α) f normalized); let bias := Gen.outside.Instructions.u_mm512_set1_epi64 (α := α) f (1023 : Int); let exponent := Gen.outside.Instructions.u_mm512_sub_epi64 (α := α) f exponent_field bias; let shifter := Gen.simd.v8.V8.splat_like (α := α) self (6755399441055744.0 : α); let shifter_bits := Gen.outside.Instructions.u_mm512_castpd_si512 (α := α) f shifter.lanes; let summed := Gen.outside.Instructions.u_mm512_add_epi64 (α := α) f shifter_bits exponent; let exponent_value := Gen.simd.v8.V8.sub (α := α) (Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_castsi512_pd (α := α) f summed)) shifter; (mantissa_value, exponent_value))

@[nospecialize] def Gen.simd.v8.V8.sqrt {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : (Gen.simd.v8.V8 α) :=
  Gen.simd.v8.V8.with' (α := α) self (Gen.outside.Instructions.u_mm512_sqrt_pd (α := α) self.simd.avx512f self.lanes)

@[nospecialize] def Gen.simd.v8.V8.store {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) (lanes : (Array α)) : (Array α) := Id.run do
  let mut lanes := lanes
  lanes := Gen.outside.Register.numbers (α := α) self.lanes
  return lanes

@[nospecialize] def Gen.simd.v8.V8.to_array {α : Type} [Num α] (self : (Gen.simd.v8.V8 α)) : (Array α) := Id.run do
  let mut lanes := Array.replicate (Int.toNat (8 : Int)) (0.0 : α)
  let t'2 := Gen.simd.v8.V8.store (α := α) self lanes
  lanes := t'2
  return lanes

@[nospecialize] def Gen.simd.v8.V8.zero {α : Type} [Num α] (tok : Gen.simd.v8.Avx512) : (Gen.simd.v8.V8 α) :=
  ({ lanes := Gen.outside.Instructions.u_mm512_setzero_pd (α := α) tok.f0.avx512f, simd := tok.f0 } : (Gen.simd.v8.V8 α))

end ProjModel
