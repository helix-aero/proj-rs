import ProjProofs.Reals
import ProjModel.Gen.simd.neon.s01

/-!
# NEON: two registers of two lanes hold a packet of four

`t2_holds v p`: the four numbers of `v`, low register first, are the lanes of `p`. `t2_marks m q`: each lane of `m`
is all ones where `q` is true and zero elsewhere.
-/

namespace ProjModel.T2Neon
open Gen.outside Gen.simd.neon

variable {α : Type} [Num α]

def t2_holds (v : Gen.simd.neon.V4 α) (p : Packet α) : Prop :=
  v.low.lanes.size = 2 ∧ v.high.lanes.size = 2 ∧ (v.low.lanes ++ v.high.lanes).map Lane.number = p.lanes

def t2_marks (m : Mask α) (q : PacketMask) : Prop :=
  m.low.lanes.size = 2 ∧ m.high.lanes.size = 2 ∧ m.low.lanes ++ m.high.lanes = q.lanes.map Lane.of_test

/-- Every lane is a number, not bits. -/
def t2_plain (v : Gen.simd.neon.V4 α) : Prop := ∀ l ∈ v.low.lanes ++ v.high.lanes, ∃ x, l = Lane.Number x

theorem t2_two {β : Type} (a : Array β) (h : a.size = 2) : ∃ x y, a = #[x, y] := by
  rcases a with ⟨l⟩
  match l, h with
  | [x, y], _ => exact ⟨x, y, rfl⟩

theorem t2_holds_iff (v : Gen.simd.neon.V4 α) (p : Packet α) : t2_holds v p ↔ ∃ a b c d n,
    v = ⟨⟨#[a, b]⟩, ⟨#[c, d]⟩, n⟩ ∧ p = ⟨#[a.number, b.number, c.number, d.number]⟩ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases v with ⟨⟨lo⟩, ⟨hi⟩, n⟩
    rcases p with ⟨p⟩
    obtain ⟨a, b, rfl⟩ := t2_two lo h1
    obtain ⟨c, d, rfl⟩ := t2_two hi h2
    refine ⟨a, b, c, d, n, rfl, ?_⟩
    simp at h3
    rw [← h3]
  · rintro ⟨a, b, c, d, n, rfl, rfl⟩
    simp [t2_holds]

theorem t2_marks_iff (m : Mask α) (q : PacketMask) : t2_marks m q ↔ ∃ a b c d n,
    m = ⟨⟨#[Lane.of_test a, Lane.of_test b]⟩, ⟨#[Lane.of_test c, Lane.of_test d]⟩, n⟩ ∧ q = ⟨#[a, b, c, d]⟩ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases m with ⟨⟨lo⟩, ⟨hi⟩, n⟩
    rcases q with ⟨q⟩
    obtain ⟨a, b, rfl⟩ := t2_two lo h1
    obtain ⟨c, d, rfl⟩ := t2_two hi h2
    have hs : q.size = 4 := by simpa using (congrArg Array.size h3).symm
    rcases q with ⟨q⟩
    match q, hs with
    | [x, y, z, w], _ =>
      simp at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact ⟨x, y, z, w, n, rfl, rfl⟩
  · rintro ⟨a, b, c, d, n, rfl, rfl⟩
    simp [t2_marks]

theorem t2_test_or (a b : Bool) :
    Lane.Bits (Rs.bitOr (Lane.of_test a : Lane α).bits (Lane.of_test b : Lane α).bits) = (Lane.of_test (a || b) : Lane α) := by
  cases a <;> cases b <;> simp [Lane.of_test, Lane.bits, ONES] <;> decide

theorem t2_test_and (a b : Bool) :
    Lane.Bits (Rs.bitAnd (Lane.of_test a : Lane α).bits (Lane.of_test b : Lane α).bits) = (Lane.of_test (a && b) : Lane α) := by
  cases a <;> cases b <;> simp [Lane.of_test, Lane.bits, ONES] <;> decide

theorem t2_test_not (a : Bool) :
    Lane.Bits (Rs.bitXor (Lane.of_test a : Lane α).bits (2 ^ 64 - 1)) = (Lane.of_test (!a) : Lane α) := by
  cases a <;> simp [Lane.of_test, Lane.bits, ONES] <;> decide

theorem t2_choose (a : Bool) (y n : Lane α) : (Lane.of_test a : Lane α).choose y n = if a = true then y else n := by
  cases a <;> simp [Lane.of_test, Lane.bits, ONES, Lane.choose]

theorem t2_choose_sign (y n : Lane α) :
    (Lane.Bits (Gen.simd.neon.SIGN_BIT (α := α)) : Lane α).choose y n = Lane.Number (Num.copysign n.number y.number) := by
  simp [Lane.bits, ONES, SIGN, Lane.choose, Gen.simd.neon.SIGN_BIT]

@[local simp] theorem t2_number (x : α) : (Lane.Number x : Lane α).number = x := rfl

/-- The four operations and `mul_add` are those of the packet, lane by lane, on any four numbers. -/
theorem t2_arithmetic {a b c : Gen.simd.neon.V4 α} {p q r : Packet α} (ha : t2_holds a p) (hb : t2_holds b q)
    (hc : t2_holds c r) :
    t2_holds (a.add b) (p.add q) ∧ t2_holds (a.sub b) (p.sub q) ∧ t2_holds (a.mul b) (p.mul q) ∧
    t2_holds (a.div b) (p.div q) ∧ t2_holds (a.mul_add b c) (p.mul_add q r) := by
  rw [t2_holds_iff] at ha hb hc
  obtain ⟨a0, a1, a2, a3, n, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, m, rfl, rfl⟩ := hb
  obtain ⟨c0, c1, c2, c3, k, rfl, rfl⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [t2_holds, V4.add, V4.sub, V4.mul, V4.div, V4.mul_add, V4.with', Instructions.vaddq_f64, Instructions.vsubq_f64,
      Instructions.vmulq_f64, Instructions.vdivq_f64, Instructions.vfmaq_f64, Register.with', Packet.add, Packet.sub,
      Packet.mul, Packet.div, Packet.mul_add, Packet.with', Lane.number]

/-- The operations on one packet, lane by lane. -/
theorem t2_unary {a b : Gen.simd.neon.V4 α} {p q : Packet α} (ha : t2_holds a p) (hb : t2_holds b q) :
    t2_holds a.neg p.neg ∧ t2_holds a.abs p.abs ∧ t2_holds a.sqrt p.sqrt ∧ t2_holds a.floor p.floor ∧
    t2_holds a.round p.round ∧ t2_holds (a.copysign b) (p.copysign q) := by
  rw [t2_holds_iff] at ha hb
  obtain ⟨a0, a1, a2, a3, n, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, m, rfl, rfl⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [t2_holds, V4.neg, V4.abs, V4.sqrt, V4.floor, V4.round, V4.copysign, V4.with', Instructions.vnegq_f64,
      Instructions.vabsq_f64, Instructions.vsqrtq_f64, Instructions.vrndmq_f64, Instructions.vrndnq_f64,
      Instructions.vdupq_n_u64, Instructions.vbslq_f64, Register.filled, Register.each, Packet.neg, Packet.abs,
      Packet.sqrt, Packet.floor, Packet.round, Packet.copysign, Packet.each, Packet.with', Lane.number,
      t2_choose_sign, show Array.replicate 2 (Lane.Bits (Gen.simd.neon.SIGN_BIT (α := α)) : Lane α) = #[_, _] from rfl]

/-- The comparisons mark the lanes the packet's do. -/
theorem t2_compare {a b : Gen.simd.neon.V4 α} {p q : Packet α} (ha : t2_holds a p) (hb : t2_holds b q) :
    t2_marks (a.eq b) (p.eq q) ∧ t2_marks (a.lt b) (p.lt q) ∧ t2_marks (a.le b) (p.le q) ∧ t2_marks (a.gt b) (p.gt q) ∧
    t2_marks (a.ge b) (p.ge q) ∧ t2_marks a.is_finite p.is_finite := by
  rw [t2_holds_iff] at ha hb
  obtain ⟨a0, a1, a2, a3, n, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, m, rfl, rfl⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [t2_marks, V4.eq, V4.lt, V4.le, V4.gt, V4.ge, V4.is_finite, V4.mask, V4.abs, V4.splat_like, V4.with',
      Instructions.vceqq_f64, Instructions.vcltq_f64, Instructions.vcleq_f64, Instructions.vcgtq_f64,
      Instructions.vcgeq_f64, Instructions.vabsq_f64, Instructions.vdupq_n_f64, Register.with', Register.each,
      Register.filled, Packet.eq, Packet.lt, Packet.le, Packet.gt, Packet.ge, Packet.is_finite, Packet.test,
      Array.replicate_succ]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `select`, `max` and `min`: the second operand where the comparison fails. -/
theorem t2_select {m : Mask α} {t : PacketMask} {a b : Gen.simd.neon.V4 α} {p q : Packet α} (hm : t2_marks m t)
    (ha : t2_holds a p) (hb : t2_holds b q) :
    t2_holds (V4.select m a b) (Packet.select t p q) ∧ t2_holds (a.max' b) (p.max' q) ∧
    t2_holds (a.min' b) (p.min' q) := by
  have hl := (t2_compare ha hb).2.1
  have hg := (t2_compare ha hb).2.2.2.1
  have key : ∀ {m : Mask α} {t : PacketMask}, t2_marks m t → t2_holds (V4.select m a b) (Packet.select t p q) := by
    intro m t hm
    rw [t2_holds_iff] at ha hb
    rw [t2_marks_iff] at hm
    obtain ⟨a0, a1, a2, a3, n, rfl, rfl⟩ := ha
    obtain ⟨b0, b1, b2, b3, k, rfl, rfl⟩ := hb
    obtain ⟨m0, m1, m2, m3, l, rfl, rfl⟩ := hm
    simp [t2_holds, V4.select, V4.with', Instructions.vbslq_f64, Packet.select, t2_choose, apply_ite Lane.number]
  refine ⟨key hm, ?_, ?_⟩
  · have e : p.max' q = Packet.select (p.gt q) p q := by
      rw [t2_holds_iff] at ha hb
      obtain ⟨a0, a1, a2, a3, n, rfl, rfl⟩ := ha
      obtain ⟨b0, b1, b2, b3, k, rfl, rfl⟩ := hb
      simp [Packet.max', Packet.with', Packet.select, Packet.gt, Packet.test]
    rw [e]
    exact key hg
  · have e : p.min' q = Packet.select (p.lt q) p q := by
      rw [t2_holds_iff] at ha hb
      obtain ⟨a0, a1, a2, a3, n, rfl, rfl⟩ := ha
      obtain ⟨b0, b1, b2, b3, k, rfl, rfl⟩ := hb
      simp [Packet.min', Packet.with', Packet.select, Packet.lt, Packet.test]
    rw [e]
    exact key hl

/-- The operations on masks. -/
theorem t2_masks {m n : Mask α} {t u : PacketMask} (hm : t2_marks m t) (hn : t2_marks n u) :
    t2_marks (m.and n) (t.and (α := α) u) ∧ t2_marks (m.or n) (t.or (α := α) u) ∧ t2_marks m.not (t.not (α := α)) ∧
    m.any = t.any (α := α) ∧ m.all = t.all (α := α) ∧ m.bits = t.bits (α := α) := by
  rw [t2_marks_iff] at hm hn
  obtain ⟨m0, m1, m2, m3, l, rfl, rfl⟩ := hm
  obtain ⟨n0, n1, n2, n3, k, rfl, rfl⟩ := hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t2_marks, Mask.and, Mask.with', Instructions.vandq_u64, Register.with', PacketMask.and, t2_test_and]
  · simp [t2_marks, Mask.or, Mask.with', Instructions.vorrq_u64, Register.with', PacketMask.or, t2_test_or]
  · have := t2_test_not (α := α)
    simp only [Lane.bits] at this
    simp [t2_marks, Mask.not, Mask.with', Instructions.veorq_u64, Instructions.vdupq_n_u64, Register.with',
      Register.filled, PacketMask.not, Array.replicate_succ]
    simpa [Lane.bits] using ⟨this m0, this m1, this m2, this m3⟩
  · simp only [Mask.any, Instructions.vorrq_u64, Register.with', PacketMask.any, Instructions.vgetq_lane_u64]
    simp [t2_test_or, Rs.idx, Rs.wrapU]
    cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> simp [Lane.of_test, Lane.bits, ONES] <;> decide
  · simp only [Mask.all, Instructions.vandq_u64, Register.with', PacketMask.all, Instructions.vgetq_lane_u64]
    simp [t2_test_and, Rs.idx, Rs.wrapU]
    cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> simp [Lane.of_test, Lane.bits, ONES]
  · simp only [Mask.bits, Instructions.vshrq_n_u64, Register.each, PacketMask.bits, Instructions.vgetq_lane_u64]
    cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;>
      simp [Lane.of_test, Lane.bits, ONES, Rs.idx, Rs.wrapU, packed, Rs.shr, Rs.shl, Rs.bitOr, Except.toOption]

/-- What `with` and `mask` build, for both structures. -/
theorem t2_rebuilt (v : Gen.simd.neon.V4 α) (m : Mask α) (low high : Register α) :
    v.with' low high = ⟨low, high, v.simd⟩ ∧ m.with' low high = ⟨low, high, m.simd⟩ ∧
    v.mask low high = ⟨low, high, v.simd⟩ := ⟨rfl, rfl, rfl⟩

/-- A register made of numbers holds them, and gives them back. -/
theorem t2_carried (tok : Gen.simd.neon.Neon) (width : PacketToken) (hw : width.width = 4) (v : Gen.simd.neon.V4 α)
    (p : Packet α) (hv : t2_holds v p) (x : α) (l old : Array α) (hl : l.size = 4) :
    t2_holds (V4.splat tok x) (Packet.splat width x) ∧ t2_holds (V4.zero tok : Gen.simd.neon.V4 α) (Packet.zero width) ∧
    t2_holds (v.splat_like x) (p.splat_like x) ∧ t2_holds (V4.load tok l) (Packet.load width l) ∧
    t2_holds (v.reload l) (p.reload l) ∧ v.store old = p.lanes ∧ v.to_array = p.to_array ∧
    (V4.load tok l).to_array = l := by
  rw [t2_holds_iff] at hv
  obtain ⟨a, b, c, d, n, rfl, rfl⟩ := hv
  rcases l with ⟨l⟩
  match l, hl with
  | [x0, x1, x2, x3], _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [t2_holds, V4.splat, V4.zero, V4.splat_like, V4.load, V4.reload, V4.store, V4.to_array, V4.with', hw,
        Instructions.vdupq_n_f64, Register.filled, Register.of, Register.numbers, Packet.splat, Packet.zero,
        Packet.splat_like, Packet.load, Packet.reload, Packet.to_array, Rs.idx, Array.replicate_succ]

/-- The token exists exactly when the processor says it has NEON, and `vectorize` runs what it is given. -/
theorem t2_token {β : Type} [Inhabited β] (tok : Gen.simd.neon.Neon) (f : Unit → β) :
    (Gen.simd.neon.Neon.detect (α := α) = if Rs.World.hasUnit "neon" = true then some ⟨⟨⟨⟩⟩⟩ else none) ∧
    Gen.simd.neon.Neon.vectorize (α := α) tok f = f () := by
  refine ⟨?_, rfl⟩
  unfold Gen.simd.neon.Neon.detect Gen.outside.Neon.try_new has_unit
  split <;> rfl

/-! ## Integers in the lanes -/

/-- `x as i64`. -/
def t2_sat (x : α) : Int := Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) x

theorem t2_sat_range (x : α) : -(2 ^ 63) ≤ t2_sat x ∧ t2_sat x ≤ 2 ^ 63 - 1 := by
  simp only [t2_sat, Rs.satInt]
  split
  · omega
  · split <;> omega

theorem t2_wrapped_eq (n : Int) : wrapped (α := α) n = n % 18446744073709551616 := rfl
theorem t2_signed_eq (n : Int) : signed (α := α) n =
    if 9223372036854775808 ≤ n then n - 18446744073709551616 else n := rfl

theorem t2_signed_wrapped (n : Int) (h0 : -(2 ^ 63) ≤ n) (h1 : n ≤ 2 ^ 63 - 1) :
    signed (α := α) (wrapped (α := α) n) = n := by
  rw [t2_wrapped_eq, t2_signed_eq]
  split <;> omega

theorem t2_bit (n s : Int) (h0 : 0 ≤ s) (h1 : s ≤ 63) :
    (Lane.Bits (wrapped (α := α) (Rs.shr (signed (α := α) (wrapped (α := α) (Rs.shl (wrapped (α := α) n) s))) 63)) : Lane α) =
    Lane.of_test (decide (Rs.bitAnd (Rs.shr (wrapped (α := α) n) (63 - s)) 1 = 1)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ, wrapped (α := α) n = w := ⟨(wrapped (α := α) n).toNat, by rw [t2_wrapped_eq]; omega⟩
  rw [hw]
  obtain ⟨S, rfl⟩ : ∃ S : ℕ, s = S := ⟨s.toNat, by omega⟩
  have hS : (63 - (S : Int)).toNat = 63 - S := by omega
  have hPQ : (2 : ℕ) ^ (63 - S) * 2 ^ S = 9223372036854775808 := by
    rw [← pow_add, show 63 - S + S = 63 by omega]; norm_num
  have hP : 0 < (2 : ℕ) ^ (63 - S) := by positivity
  have hQ : 0 < (2 : ℕ) ^ S := by positivity
  have hp : ((2 : Int) ^ (63 - S)) = ((2 ^ (63 - S) : ℕ) : Int) := by push_cast; rfl
  have hq : ((2 : Int) ^ S) = ((2 ^ S : ℕ) : Int) := by push_cast; rfl
  simp only [Rs.shr, Rs.shl, Rs.bitAnd, hS, Int.toNat_natCast, hp, hq, t2_wrapped_eq, t2_signed_eq]
  generalize (2 : ℕ) ^ (63 - S) = P at *
  generalize (2 : ℕ) ^ S = Q at *
  have e1 : ((w : Int) / (P : Int)).toNat = w / P := by rw [← Int.natCast_ediv, Int.toNat_natCast]
  have e2 : (w / P &&& (1 : Int).toNat) = w / P % 2 := Nat.and_one_is_mod _
  rw [e1, e2]
  have h3 : w = P * (w / P) + w % P := (Nat.div_add_mod w P).symm
  have h4 : w % P < P := Nat.mod_lt _ hP
  have h5 : w * Q = 9223372036854775808 * (w / P) + (w % P) * Q := by
    calc w * Q = (P * (w / P) + w % P) * Q := by rw [← h3]
      _ = P * Q * (w / P) + (w % P) * Q := by ring
      _ = _ := by rw [hPQ]
  have h6 : (w % P) * Q < 9223372036854775808 := by
    rw [← hPQ]; exact Nat.mul_lt_mul_of_pos_right h4 hQ
  have h7 : ((w : Int) * (Q : Int)) = ((w * Q : ℕ) : Int) := by push_cast; rfl
  rw [h7, h5]
  generalize w % P * Q = t at *
  generalize w / P = c at *
  have h8 : (2 : Int) ^ (63 : Int).toNat = 9223372036854775808 := by norm_num
  rw [h8]
  simp only [Lane.of_test, Lane.Bits.injEq, decide_eq_true_eq]
  have h9 : (ONES (α := α) : Int) = 18446744073709551615 := rfl
  rw [h9]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  split <;> split <;> omega

/-- Read as signed integers, the lanes of `integer_bits` are the four numbers cut to `i64`. -/
theorem t2_integer_bits {v : Gen.simd.neon.V4 α} {p : Packet α} (hv : t2_holds v p) :
    v.integer_bits.1.lanes.size = 2 ∧ v.integer_bits.2.lanes.size = 2 ∧
    (v.integer_bits.1.lanes ++ v.integer_bits.2.lanes).map (fun l => signed (α := α) l.bits) = p.lanes.map t2_sat := by
  rw [t2_holds_iff] at hv
  obtain ⟨a, b, c, d, n, rfl, rfl⟩ := hv
  have key : ∀ x : α, signed (α := α) (wrapped (α := α) (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) x)) = t2_sat x :=
    fun x => t2_signed_wrapped _ (t2_sat_range x).1 (t2_sat_range x).2
  refine ⟨by simp [V4.integer_bits, Instructions.vcvtq_s64_f64, Register.each],
    by simp [V4.integer_bits, Instructions.vcvtq_s64_f64, Register.each], ?_⟩
  simp only [V4.integer_bits, Instructions.vcvtq_s64_f64, Register.each, List.map_toArray, List.map,
    List.append_toArray, List.cons_append, List.nil_append, Lane.bits, key]

/-- `integer_bit_mask` marks the lanes whose integer has bit `63 - SHIFT` set, for each shift of a 64 bit lane. -/
theorem t2_integer_bit_mask {v : Gen.simd.neon.V4 α} {p : Packet α} (hv : t2_holds v p) (s : Int) (h0 : 0 ≤ s)
    (h1 : s ≤ 63) : t2_marks (v.integer_bit_mask s) (p.integer_bit_mask s) := by
  rw [t2_holds_iff] at hv
  obtain ⟨a, b, c, d, n, rfl, rfl⟩ := hv
  rw [t2_marks_iff]
  refine ⟨_, _, _, _, n, ?_, by simp only [Packet.integer_bit_mask, List.map_toArray, List.map]; rfl⟩
  simp only [V4.integer_bit_mask, V4.integer_bits, V4.mask, Instructions.vcvtq_s64_f64, Instructions.vshrq_n_s64,
    Instructions.vshlq_n_s64, shifted_left, Register.each, List.map_toArray, List.map, Lane.bits]
  simp only [t2_bit _ s h0 h1]

/-- The lanes with a sign, for registers made of numbers. -/
theorem t2_sign_mask {v : Gen.simd.neon.V4 α} {p : Packet α} (hv : t2_holds v p) (hn : t2_plain v) :
    t2_marks v.sign_mask p.sign_mask := by
  rw [t2_holds_iff] at hv
  obtain ⟨a, b, c, d, n, rfl, rfl⟩ := hv
  simp [t2_plain] at hn
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hn
  simp [t2_marks, V4.sign_mask, V4.mask, Instructions.vcltq_s64, Instructions.vdupq_n_s64, Register.with',
    Register.filled, Packet.sign_mask, Array.replicate_succ, Lane.bits, Lane.high, t2_wrapped_eq, Lane.number]

theorem t2_pow2_bits (x : α) : Num.ofBits (wrapped (α := α) (Rs.shl (wrapped (α := α)
    (wrapped (α := α) (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) x) + wrapped (α := α) 1023)) 52)) = power_of_two x := by
  simp only [power_of_two, t2_wrapped_eq, Rs.shl]
  congr 1
  have h8 : (2 : Int) ^ (52 : Int).toNat = 4503599627370496 := by norm_num
  rw [h8]
  omega

/-- `pow2`: each lane is the number whose exponent field is the lane's integer plus 1023. -/
theorem t2_pow2 {v : Gen.simd.neon.V4 α} {p : Packet α} (hv : t2_holds v p) : t2_holds v.pow2 (p.each power_of_two) := by
  rw [t2_holds_iff] at hv
  obtain ⟨a, b, c, d, n, rfl, rfl⟩ := hv
  simp only [t2_holds, V4.pow2, V4.integer_bits, V4.with', Instructions.vcvtq_s64_f64, Instructions.vshlq_n_s64,
    shifted_left, Instructions.vaddq_s64, Instructions.vdupq_n_s64, Register.each, Register.with', Register.filled,
    Packet.each, List.map_toArray, List.map, Lane.bits]
  simp [Array.replicate_succ]
  exact ⟨t2_pow2_bits a.number, t2_pow2_bits b.number, t2_pow2_bits c.number, t2_pow2_bits d.number⟩

/-- `scale_pow2` is the packet's: two products by powers of two. -/
theorem t2_scale_pow2 {v w : Gen.simd.neon.V4 α} {p q : Packet α} (hv : t2_holds v p) (hw : t2_holds w q) :
    t2_holds (v.scale_pow2 w) (p.scale_pow2 q) := by
  have hc : t2_holds (v.splat_like (0.5 : α)) (p.splat_like 0.5) :=
    (t2_carried (α := α) ⟨⟨⟨⟩⟩⟩ ⟨4⟩ rfl v p hv 0.5 (Array.replicate 4 0.5) #[] (by simp)).2.2.1
  have h1 := (t2_unary (t2_arithmetic hw hc hc).2.2.1 hc).2.2.2.2.1
  have h2 := (t2_arithmetic hv (t2_pow2 h1) hc).2.2.1
  have h3 := (t2_arithmetic hw h1 hc).2.1
  have h4 := (t2_arithmetic h2 (t2_pow2 h3) hc).2.2.1
  have e : p.scale_pow2 q = ((p.mul (((q.mul (p.splat_like 0.5)).round).each power_of_two)).mul
      ((q.sub ((q.mul (p.splat_like 0.5)).round)).each power_of_two)) := by
    rw [t2_holds_iff] at hv hw
    obtain ⟨a, b, c, d, n, rfl, rfl⟩ := hv
    obtain ⟨a', b', c', d', n', rfl, rfl⟩ := hw
    simp [Packet.scale_pow2, Packet.with', Packet.mul, Packet.sub, Packet.round, Packet.each, Packet.splat_like,
      Array.replicate_succ]
  rw [e]
  exact h4

/-- `split_exponent` is the packet's on numbers whose bits are 64 bits, as those of `f64` are. -/
theorem t2_split_exponent {v : Gen.simd.neon.V4 α} {p : Packet α} (hv : t2_holds v p) (hn : t2_plain v)
    (hb : ∀ x ∈ p.lanes, 0 ≤ Num.toBits x ∧ Num.toBits x < 2 ^ 64) :
    t2_holds v.split_exponent.1 p.split_exponent.1 ∧ t2_holds v.split_exponent.2 p.split_exponent.2 := by
  rw [t2_holds_iff] at hv
  obtain ⟨a, b, c, d, n, rfl, rfl⟩ := hv
  simp [t2_plain] at hn
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hn
  have key : ∀ x : α, 0 ≤ Num.toBits x ∧ Num.toBits x < 2 ^ 64 → signed (α := α) (wrapped (α := α)
      (Rs.shr (Num.toBits x) 52 - wrapped (α := α) 1023)) = Rs.shr (Num.toBits x) 52 - 1023 := by
    intro x hx
    have h8 : (2 : Int) ^ (52 : Int).toNat = 4503599627370496 := by norm_num
    have : wrapped (α := α) 1023 = 1023 := rfl
    rw [this, t2_signed_wrapped] <;> simp only [Rs.shr, h8] <;> omega
  simp at hb
  obtain ⟨h1, h2, h3, h4⟩ := hb
  constructor
  · simp [t2_holds, V4.split_exponent, V4.with', Instructions.vorrq_u64, Instructions.vandq_u64, Instructions.vdupq_n_u64,
      Register.with', Register.filled, Packet.split_exponent, Packet.each, Array.replicate_succ, MANTISSA_BITS, ONE_BITS]
    simp [Lane.number, Lane.bits]
  · simp [t2_holds, V4.split_exponent, V4.with', Instructions.vcvtq_f64_s64, Instructions.vsubq_s64,
      Instructions.vshrq_n_u64, Instructions.vdupq_n_s64,
      Register.with', Register.each, Register.filled, Packet.split_exponent, Packet.each, Array.replicate_succ]
    simp only [Lane.bits]
    rw [key a (by simpa using h1), key b (by simpa using h2), key c (by simpa using h3), key d (by simpa using h4)]
    simp

/-- The bits of a double are 64 bits: the hypothesis of `t2_split_exponent` holds of the numbers the program has. -/
theorem t2_float_bits (x : Float) : 0 ≤ Num.toBits x ∧ Num.toBits x < 2 ^ 64 := by
  have h : Num.toBits x = (x.toBits.toNat : Int) := rfl
  have := x.toBits.toNat_lt
  rw [h]
  omega

/-! ## What the bits mean, over the reals -/

theorem t2_of_bits (e m : ℕ) (he : 1 ≤ e) (h2 : e ≤ 2046) (hm : m < 2 ^ 52) :
    (Num.ofBits ((e * 2 ^ 52 + m : ℕ) : Int) : ℝ) = (1 + m / 2 ^ 52) * 2 ^ ((e : ℤ) - 1023) := by
  show Real'.ofBits 52 1023 _ = _
  have h3 : (e * 2 ^ 52 + m) % 2 ^ 52 = m := by omega
  have h4 : (e * 2 ^ 52 + m) / 2 ^ 52 = e := by omega
  have h5 : e % (2 * 1023 + 2) = e := by omega
  have h6 : e / (2 * 1023 + 2) % 2 = 0 := by omega
  simp only [Real'.ofBits, Int.toNat_natCast, h3, h4, h5, h6]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have : (2 : ℝ) ^ ((e : ℤ) - (1023 : ℕ) - (52 : ℕ)) = 2 ^ ((e : ℤ) - 1023) / 2 ^ 52 := by
    rw [zpow_sub₀ (by norm_num) _ ((52 : ℕ) : ℤ), zpow_natCast]; norm_num
  rw [this]
  field_simp
  ring

/-- `2 ^ k`, for a whole `k` that an exponent field can hold. -/
theorem t2_power_of_two (k : ℤ) (h1 : -1022 ≤ k) (h2 : k ≤ 1023) : power_of_two (k : ℝ) = 2 ^ k := by
  have hs : Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (k : ℝ) = k := by
    have : Num.toInt (k : ℝ) = k := by
      show (if (0 : ℝ) ≤ k then ⌊(k : ℝ)⌋ else ⌈(k : ℝ)⌉) = k
      split <;> simp
    simp only [Rs.satInt, this]
    split
    · omega
    · split <;> omega
  have h8 : (2 : Int) ^ (52 : Int).toNat = 4503599627370496 := by norm_num
  have hw : wrapped (α := ℝ) (Rs.shl (wrapped (α := ℝ) k + 1023) 52) = (((k + 1023).toNat * 2 ^ 52 + 0 : ℕ) : Int) := by
    simp only [t2_wrapped_eq, Rs.shl, h8]
    push_cast
    omega
  simp only [power_of_two, hs]
  rw [hw, t2_of_bits _ _ (by omega) (by omega) (by norm_num)]
  have : (((k + 1023).toNat : ℕ) : ℤ) - 1023 = k := by omega
  rw [this]
  norm_num

/-- `pow2` over the reals: `2 ^ k` in each lane that holds a whole `k` of the exponent range. -/
theorem t2_pow2_exact {v : Gen.simd.neon.V4 ℝ} {k : Fin 4 → ℤ} (hv : t2_holds v ⟨Array.ofFn fun i => (k i : ℝ)⟩)
    (hk : ∀ i, -1022 ≤ k i ∧ k i ≤ 1023) : t2_holds v.pow2 ⟨Array.ofFn fun i => (2 : ℝ) ^ k i⟩ := by
  have := t2_pow2 hv
  convert this using 1
  simp only [Packet.each]
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp at h1
    simp [t2_power_of_two _ (hk ⟨i, h1⟩).1 (hk ⟨i, h1⟩).2]

/-- The nearest integer: a whole number at most one half away. -/
theorem t2_round_even (x : ℝ) : ∃ n : ℤ, round_even x = n ∧ |(n : ℝ) - x| ≤ 1 / 2 := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have hh : ((0.5 : ℝ)) = 1 / 2 := by norm_num
  have ho : ((1.0 : ℝ)) = 1 := by norm_num
  have key : ∀ near : ℤ, |(near : ℝ) - x| ≤ 1 / 2 → (near = ⌊x⌋ ∨ near = ⌊x⌋ + 1) →
      ∃ n : ℤ, Num.copysign (near : ℝ) x = n ∧ |(n : ℝ) - x| ≤ 1 / 2 := by
    intro near hd hn
    refine ⟨near, ?_, hd⟩
    rw [num_copysign]
    split
    · have : ⌊x⌋ < 0 := by exact_mod_cast lt_of_le_of_lt h0 ‹x < 0›
      have : (near : ℝ) ≤ 0 := by exact_mod_cast (show near ≤ 0 by omega)
      rw [abs_of_nonpos this]; ring
    · have : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (not_lt.mp ‹_›)
      have : (0 : ℝ) ≤ near := by exact_mod_cast (show 0 ≤ near by omega)
      rw [abs_of_nonneg this]
  simp only [round_even, num_floor]
  rw [hh, ho]
  have low : x - ⌊x⌋ ≤ 1 / 2 → |((⌊x⌋ : ℤ) : ℝ) - x| ≤ 1 / 2 := fun h => by rw [abs_le]; constructor <;> linarith
  have up : 1 / 2 ≤ x - ⌊x⌋ → |((⌊x⌋ + 1 : ℤ) : ℝ) - x| ≤ 1 / 2 := fun h => by
    push_cast; rw [abs_le]; constructor <;> linarith
  split
  · exact key _ (low (le_of_lt ‹_›)) (Or.inl rfl)
  · split
    · have := key _ (up (le_of_lt ‹_›)) (Or.inr rfl)
      push_cast at this
      exact this
    · have he : x - ⌊x⌋ = 1 / 2 := le_antisymm (not_lt.mp ‹_›) (not_lt.mp ‹_›)
      split
      · exact key _ (low he.le) (Or.inl rfl)
      · have := key _ (up he.ge) (Or.inr rfl)
        push_cast at this
        exact this

/-- `scale_pow2` over the reals: `x * 2 ^ k` for each whole `k` of the range the Rust documentation gives. -/
theorem t2_scale_exact {v w : Gen.simd.neon.V4 ℝ} {x : Fin 4 → ℝ} {k : Fin 4 → ℤ} (hv : t2_holds v ⟨Array.ofFn x⟩)
    (hw : t2_holds w ⟨Array.ofFn fun i => (k i : ℝ)⟩) (hk : ∀ i, |k i| ≤ 2000) :
    t2_holds (v.scale_pow2 w) ⟨Array.ofFn fun i => x i * 2 ^ k i⟩ := by
  have key : ∀ (y : ℝ) (m : ℤ), |m| ≤ 2000 → y * power_of_two (round_even ((m : ℝ) * (0.5 : ℝ))) *
      power_of_two ((m : ℝ) - round_even ((m : ℝ) * (0.5 : ℝ))) = y * 2 ^ m := by
    intro y m hm
    obtain ⟨h, h1, h2⟩ := t2_round_even ((m : ℝ) * (0.5 : ℝ))
    have hm' : |(m : ℝ)| ≤ 2000 := by exact_mod_cast hm
    rw [abs_le] at h2 hm'
    have h05 : ((0.5 : ℝ)) = 1 / 2 := by norm_num
    rw [h05] at h2
    have a1 : (h : ℝ) ≤ 1001 := by linarith [h2.2, hm'.2]
    have a2 : (-1001 : ℝ) ≤ h := by linarith [h2.1, hm'.1]
    have a3 : ((m - h : ℤ) : ℝ) ≤ 1001 := by push_cast; linarith [h2.1, hm'.2]
    have a4 : (-1001 : ℝ) ≤ ((m - h : ℤ) : ℝ) := by push_cast; linarith [h2.2, hm'.1]
    have b1 : h ≤ 1001 := by exact_mod_cast a1
    have b2 : -1001 ≤ h := by exact_mod_cast a2
    have b3 : m - h ≤ 1001 := by exact_mod_cast a3
    have b4 : -1001 ≤ m - h := by exact_mod_cast a4
    have e : (m : ℝ) - (h : ℝ) = ((m - h : ℤ) : ℝ) := by push_cast; rfl
    rw [h1, e, t2_power_of_two h (by omega) (by omega), t2_power_of_two (m - h) (by omega) (by omega), mul_assoc,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    ring
  have := t2_scale_pow2 hv hw
  convert this using 1
  simp only [Packet.scale_pow2, Packet.with']
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp at h1
    simp [key _ _ (hk ⟨i, h1⟩)]

theorem t2_split_mantissa (e m : ℕ) (hm : m < 2 ^ 52) :
    Rs.bitOr (Rs.bitAnd ((e * 2 ^ 52 + m : ℕ) : Int) 4503599627370495) 4607182418800017408 =
        ((1023 * 2 ^ 52 + m : ℕ) : Int) := by
  have a1 : ∀ w : ℕ, w &&& 4503599627370495 = w % 2 ^ 52 := fun w => Nat.and_two_pow_sub_one_eq_mod w 52
  have a2 : 4607182418800017408 ||| m = 4607182418800017408 + m := (Nat.two_pow_add_eq_or_of_lt hm 1023).symm
  show Int.ofNat ((Int.ofNat ((e * 2 ^ 52 + m) &&& 4503599627370495)).toNat ||| 4607182418800017408) = _
  have a3 : (e * 2 ^ 52 + m) % 2 ^ 52 = m := by omega
  have a4 : (Int.ofNat m).toNat = m := rfl
  rw [a1, a3, a4, Nat.or_comm, a2]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  omega

theorem t2_split_exponent_field (e m : ℕ) (he : 1 ≤ e ∧ e ≤ 2046) (hm : m < 2 ^ 52) :
    signed (α := α) (wrapped (α := α) (Rs.shr ((e * 2 ^ 52 + m : ℕ) : Int) 52 - wrapped (α := α) 1023)) =
      (e : ℤ) - 1023 := by
  have h : Rs.shr ((e * 2 ^ 52 + m : ℕ) : Int) 52 = e := by
    have h8 : (2 : Int) ^ (52 : Int).toNat = 4503599627370496 := by norm_num
    simp only [Rs.shr, h8]
    omega
  have h1 : wrapped (α := α) 1023 = 1023 := rfl
  rw [h, h1, t2_signed_wrapped _ (by omega) (by omega)]

theorem t2_bits_number (b : Int) : (Lane.Bits b : Lane α).number = Num.ofBits b := rfl

/-- Mantissa and exponent of four positive normal numbers written as bits: `m` in `[1, 2)`, `e` whole, `m * 2 ^ e` the
number. -/
theorem t2_split_exact (n : Gen.outside.Neon) (e m : Fin 4 → ℕ) (he : ∀ i, 1 ≤ e i ∧ e i ≤ 2046) (hm : ∀ i, m i < 2 ^ 52) :
    let bits : Fin 4 → Lane ℝ := fun i => Lane.Bits ((e i * 2 ^ 52 + m i : ℕ) : Int)
    let v : Gen.simd.neon.V4 ℝ := ⟨⟨#[bits 0, bits 1]⟩, ⟨#[bits 2, bits 3]⟩, n⟩
    t2_holds v ⟨Array.ofFn fun i => (1 + (m i : ℝ) / 2 ^ 52) * 2 ^ ((e i : ℤ) - 1023)⟩ ∧
    t2_holds v.split_exponent.1 ⟨Array.ofFn fun i => 1 + (m i : ℝ) / 2 ^ 52⟩ ∧
    t2_holds v.split_exponent.2 ⟨Array.ofFn fun i => (((e i : ℤ) - 1023 : ℤ) : ℝ)⟩ ∧
    ∀ i, 1 ≤ 1 + (m i : ℝ) / 2 ^ 52 ∧ 1 + (m i : ℝ) / 2 ^ 52 < 2 := by
  have k1 : ∀ i, Lane.number (Lane.Bits ((e i * 2 ^ 52 + m i : ℕ) : Int) : Lane ℝ) =
      (1 + (m i : ℝ) / 2 ^ 52) * 2 ^ ((e i : ℤ) - 1023) := by
    intro i
    rw [t2_bits_number]
    exact t2_of_bits _ _ (he i).1 (he i).2 (hm i)
  have k2 : ∀ i, Lane.number (Lane.Bits (Rs.bitOr (Rs.bitAnd ((e i * 2 ^ 52 + m i : ℕ) : Int) 4503599627370495)
      4607182418800017408) : Lane ℝ) = 1 + (m i : ℝ) / 2 ^ 52 := by
    intro i
    rw [t2_split_mantissa _ _ (hm i), t2_bits_number, t2_of_bits 1023 (m i) (by norm_num) (by norm_num) (hm i)]
    rw [show ((1023 : ℕ) : ℤ) - 1023 = 0 from rfl, zpow_zero, mul_one]
  have k3 := fun i => t2_split_exponent_field (α := ℝ) (e i) (m i) (he i) (hm i)
  intro bits v
  have hv : ∀ i, bits i = Lane.Bits ((e i * 2 ^ 52 + m i : ℕ) : Int) := fun _ => rfl
  generalize hN : (fun i => (e i * 2 ^ 52 + m i : ℕ)) = N at *
  have hN' : ∀ i, (e i * 2 ^ 52 + m i : ℕ) = N i := fun i => congrFun hN i
  simp only [hN'] at k1 k2 k3 hv
  have ofn : ∀ f : Fin 4 → ℝ, Array.ofFn f = #[f 0, f 1, f 2, f 3] := fun f => by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp at h1
      match i, h1 with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
      | 3, _ => simp
  simp only [v, hv, ofn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [t2_holds, List.map_toArray, List.map, List.append_toArray, List.cons_append, List.nil_append, k1,
      List.size_toArray, List.length_cons, List.length_nil, and_self]
  · simp only [t2_holds, V4.split_exponent, V4.with', Instructions.vorrq_u64, Instructions.vandq_u64,
      Instructions.vdupq_n_u64, Register.with', Register.filled, MANTISSA_BITS, ONE_BITS,
      show (2 : Int).toNat = 2 from rfl, show ∀ l : Lane ℝ, Array.replicate 2 l = #[l, l] from fun _ => rfl,
      List.zip_toArray, List.zip, List.zipWith, List.map_toArray, List.map,
      List.append_toArray, List.cons_append, List.nil_append, Lane.bits, k2,
      List.size_toArray, List.length_cons, List.length_nil, and_self]
  · simp only [t2_holds, V4.split_exponent, V4.with', Instructions.vcvtq_f64_s64, Instructions.vsubq_s64,
      Instructions.vshrq_n_u64, Instructions.vdupq_n_s64, Register.with', Register.each, Register.filled,
      show (2 : Int).toNat = 2 from rfl, show ∀ l : Lane ℝ, Array.replicate 2 l = #[l, l] from fun _ => rfl,
      List.zip_toArray, List.zip, List.zipWith, List.map_toArray, List.map,
      List.append_toArray, List.cons_append, List.nil_append, Lane.bits, k3, t2_number, num_ofInt,
      List.size_toArray, List.length_cons, List.length_nil, and_self]
  · intro i
    have h : (m i : ℝ) < 2 ^ 52 := by exact_mod_cast hm i
    have : (m i : ℝ) / 2 ^ 52 < 1 := by rw [div_lt_one (by positivity)]; exact h
    have : 0 ≤ (m i : ℝ) / 2 ^ 52 := by positivity
    constructor <;> linarith

end ProjModel.T2Neon
