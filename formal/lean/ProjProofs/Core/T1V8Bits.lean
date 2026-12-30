import ProjProofs.Core.T1Bits
import ProjProofs.Core.T1V8

/-! # AVX-512: whole numbers and exponents through the 64 bits of a lane -/

set_option linter.unusedSectionVars false

namespace ProjModel.T1V8Bits

open T1Lanes T1Bits T1V8

section any_number
variable {α : Type} [Num α]

/-- What the integer instructions leave in each lane of eight numbers, for any bits the numbers may have: sums, shifts and masks modulo `2^64`. -/
theorem t1_v8_lanes (s : Gen.outside.V4) (p : Gen.outside.Packet α) (h : p.lanes.size = 8) (SHIFT : Int) (l : 0 ≤ SHIFT) (u : SHIFT ≤ 63) :
    Gen.simd.v8.V8.integer_bits (α := α) (t1_v8 s p) =
        ⟨p.lanes.map fun x => .Bits ((Num.toBits (x + (6755399441055744.0 : α)) - Num.toBits (6755399441055744.0 : α)) % 2 ^ 64)⟩ ∧
      Gen.simd.v8.V8.pow2 (α := α) (t1_v8 s p) =
        ⟨⟨p.lanes.map fun x => .Bits ((((Num.toBits (x + (6755399441055744.0 : α)) - Num.toBits (6755399441055744.0 : α)) % 2 ^ 64 + 1023) % 2 ^ 64) * 2 ^ 52 % 2 ^ 64)⟩, s⟩ ∧
      Gen.simd.v8.V8.integer_bit_mask (α := α) (t1_v8 s p) SHIFT =
        ⟨Gen.outside.packed (α := α) (p.lanes.map fun x => decide ((Num.toBits (x + (6755399441055744.0 : α)) - Num.toBits (6755399441055744.0 : α)) % 2 ^ 64 * 2 ^ SHIFT.toNat % 2 ^ 64 ≥ 2 ^ 63)), s⟩ := by
  have e : p.lanes.size = (8 : Int).toNat := h
  have b : Gen.simd.v8.V8.integer_bits (α := α) (t1_v8 s p) =
      ⟨p.lanes.map fun x => .Bits ((Num.toBits (x + (6755399441055744.0 : α)) - Num.toBits (6755399441055744.0 : α)) % 18446744073709551616)⟩ := by
    simp only [Gen.simd.v8.V8.integer_bits, Gen.simd.v8.V8.splat_like, Gen.simd.v8.V8.add, Gen.simd.v8.V8.with', t1_v8, Gen.outside.Register.of,
      Gen.outside.Instructions.u_mm512_set1_pd, Gen.outside.Instructions.u_mm512_castpd_si512, Gen.outside.Instructions.u_mm512_add_pd,
      Gen.outside.Instructions.u_mm512_sub_epi64, t1_right _ _ _ _ _ e]
    rfl
  refine ⟨b.trans ?_, ?_, ?_⟩
  · norm_num
  · unfold Gen.simd.v8.V8.pow2
    rw [b]
    simp only [Gen.simd.v8.V8.with', Gen.outside.Instructions.u_mm512_set1_epi64, Gen.outside.Instructions.u_mm512_castsi512_pd,
      Gen.outside.Instructions.u_mm512_add_epi64, Gen.outside.Instructions.u_mm512_slli_epi64, Gen.outside.shifted_left, t1_right _ _ _ _ _ e, t1_all]
    rfl
  · unfold Gen.simd.v8.V8.integer_bit_mask
    rw [b]
    have c : Gen.outside.wrapped (α := α) SHIFT = SHIFT := by
      show SHIFT % 18446744073709551616 = SHIFT
      omega
    have f : Gen.outside.Lane.bits (α := α) (Rs.idx (Gen.outside.Instructions.u_mm_set1_epi64x (α := α) s.sse2 SHIFT).lanes 0) = SHIFT := c
    simp only [Gen.simd.v8.V8.mask, Gen.outside.Instructions.u_mm512_sll_epi64, Gen.outside.Instructions.u_mm512_movepi64_mask, Gen.outside.shifted_left, t1_all, Array.map_map]
    refine congrArg (fun z => Gen.simd.v8.Mask.mk (Gen.outside.packed (α := α) z) s) ?_
    refine t1_map_congr _ _ _ fun x _ => ?_
    show decide (Gen.outside.wrapped (α := α) (Rs.shl _ (Gen.outside.Lane.bits (α := α) (Rs.idx (Gen.outside.Instructions.u_mm_set1_epi64x (α := α) s.sse2 SHIFT).lanes 0))) ≥ _) = _
    rw [f]
    rfl

end any_number

noncomputable section

variable (tb : ℝ → Int) (g : t1_good tb)
include g

private theorem t1_whole8 (k : ℤ) (l : -2 ^ 51 ≤ k) (u : k < 2 ^ 51) :
    (tb ((k : ℝ) + (6755399441055744.0 : ℝ)) - tb (6755399441055744.0 : ℝ)) % 2 ^ 64 = k % 18446744073709551616 := by
  rw [t1_shifter_bits tb g k l u, t1_shifter tb g]; norm_num

/-- `integer_bits` of whole numbers from `-2^51` to under `2^51` is these numbers as 64-bit integers, in two's complement. -/
theorem t1_v8_integer_bits (s : Gen.outside.V4) (ks : Array ℤ) (h : ks.size = 8) (r : ∀ k ∈ ks, -2 ^ 51 ≤ k ∧ k < 2 ^ 51) :
    @Gen.simd.v8.V8.integer_bits ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s (t1_reals ks)) =
      ⟨ks.map fun k => .Bits (k % 18446744073709551616)⟩ := by
  refine ((@t1_v8_lanes ℝ (t1_num tb) s (t1_reals ks) ((t1_reals_size ks).trans h) 0 (by norm_num) (by norm_num)).1).trans ?_
  simp only [t1_reals, Array.map_map]
  refine congrArg Gen.outside.Register.mk (t1_map_congr _ _ _ fun k hk => ?_)
  exact congrArg Gen.outside.Lane.Bits (t1_whole8 tb g k (r k hk).1 (r k hk).2)

/-- `pow2` of whole numbers from -1022 to 1023 is `2^k`, by the exponent field alone. -/
theorem t1_v8_pow2 (s : Gen.outside.V4) (ks : Array ℤ) (h : ks.size = 8) (r : ∀ k ∈ ks, -1022 ≤ k ∧ k ≤ 1023) :
    @Gen.simd.v8.V8.pow2 ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s (t1_reals ks)) = ⟨⟨ks.map fun k => .Bits ((k + 1023) * 2 ^ 52)⟩, s⟩ ∧
      @Gen.simd.v8.V8.to_array ℝ (t1_num tb) (@Gen.simd.v8.V8.pow2 ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s (t1_reals ks))) =
        ks.map fun k => (2 : ℝ) ^ k := by
  have a : @Gen.simd.v8.V8.pow2 ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s (t1_reals ks)) = ⟨⟨ks.map fun k => .Bits ((k + 1023) * 2 ^ 52)⟩, s⟩ := by
    refine ((@t1_v8_lanes ℝ (t1_num tb) s (t1_reals ks) ((t1_reals_size ks).trans h) 0 (by norm_num) (by norm_num)).2.1).trans ?_
    simp only [t1_reals, Array.map_map]
    refine congrArg (fun z => Gen.simd.v8.V8.mk (Gen.outside.Register.mk z) s) (t1_map_congr _ _ _ fun k hk => ?_)
    refine congrArg Gen.outside.Lane.Bits ?_
    have q := r k hk
    refine (congrArg (fun z => (z + 1023) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64) (t1_whole8 tb g k (by omega) (by omega))).trans ?_
    show (k % 18446744073709551616 + 1023) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64 = _
    omega
  refine ⟨a, ?_⟩
  rw [a]
  show (ks.map _).map _ = _
  rw [Array.map_map]
  exact t1_map_congr _ _ _ fun k hk => t1_ofBits_pow k (r k hk).1 (r k hk).2

/-- `scale_pow2` does what the packet does, and gives `x * 2^k` for every whole `k` from -2044 to 2046: the two halves stay in the range of one exponent. -/
theorem t1_v8_scale_pow2 (s t : Gen.outside.V4) (p : Gen.outside.Packet ℝ) (ks : Array ℤ) (hp : p.lanes.size = 8) (h : ks.size = 8)
    (r : ∀ k ∈ ks, -2044 ≤ k ∧ k ≤ 2046) :
    @Gen.simd.v8.V8.scale_pow2 ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s p) (@t1_v8 ℝ (t1_num tb) t (t1_reals ks)) =
        @t1_v8 ℝ (t1_num tb) s (@Gen.outside.Packet.scale_pow2 ℝ (t1_num tb) p (t1_reals ks)) ∧
      @Gen.outside.Packet.scale_pow2 ℝ (t1_num tb) p (t1_reals ks) = ⟨(p.lanes.zip ks).map fun x => x.1 * (2 : ℝ) ^ x.2⟩ := by
  choose half h1 h2 h3 using t1_half
  have hs : ∀ k ∈ ks, (-1022 ≤ half k ∧ half k ≤ 1023) ∧ -1022 ≤ k - half k ∧ k - half k ≤ 1023 := by
    intro k hk
    have := r k hk
    have := h2 k
    have := h3 k
    omega
  have packet : @Gen.outside.Packet.scale_pow2 ℝ (t1_num tb) p (t1_reals ks) = ⟨(p.lanes.zip ks).map fun x => x.1 * (2 : ℝ) ^ x.2⟩ := by
    refine congrArg Gen.outside.Packet.mk ?_
    apply Array.ext
    · simp [t1_reals]
    · intro i a b
      have hi : i < ks.size := by simp at b; omega
      have m := hs ks[i] (Array.getElem_mem hi)
      simp only [t1_reals, Array.getElem_map, Array.getElem_zip]
      show p.lanes[i]'_ * Gen.outside.power_of_two (α := ℝ) (Gen.outside.round_even (α := ℝ) (((ks[i] : ℤ) : ℝ) * (0.5 : ℝ))) *
        Gen.outside.power_of_two (α := ℝ) (((ks[i] : ℤ) : ℝ) - Gen.outside.round_even (α := ℝ) (((ks[i] : ℤ) : ℝ) * (0.5 : ℝ))) = _
      rw [h1, ← Int.cast_sub, t1_power_of_two _ m.1.1 m.1.2, t1_power_of_two _ m.2.1 m.2.2, mul_assoc, ← zpow_add₀ (by norm_num)]
      congr 2
      ring
  refine ⟨?_, packet⟩
  rw [packet]
  have a : @Gen.simd.v8.V8.round ℝ (t1_num tb) (@Gen.simd.v8.V8.mul ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) t (t1_reals ks))
      (@Gen.simd.v8.V8.splat_like ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s p) (0.5 : ℝ))) = @t1_v8 ℝ (t1_num tb) t (t1_reals (ks.map half)) := by
    rw [(@t1_v8_remake ℝ (t1_num tb) s p hp (0.5 : ℝ) #[] (@t1_v8 ℝ (t1_num tb) s p) ⟨0, s⟩ ⟨#[]⟩ 0).1]
    refine (congrArg (@Gen.simd.v8.V8.round ℝ (t1_num tb)) (@t1_v8_two ℝ (t1_num tb) t s _ _).2.2.1).trans ?_
    refine ((@t1_v8_one ℝ (t1_num tb) t t t _ ⟨#[]⟩ ⟨#[]⟩).2.2.1).trans ?_
    refine congrArg (@t1_v8 ℝ (t1_num tb) t) (congrArg Gen.outside.Packet.mk ?_)
    apply Array.ext
    · simp [Gen.outside.Packet.mul, Gen.outside.Packet.with', Gen.outside.Packet.splat_like, t1_reals, hp, h]
    · intro i a b
      simp only [Gen.outside.Packet.mul, Gen.outside.Packet.with', Gen.outside.Packet.splat_like, t1_reals, Array.getElem_map,
        Array.getElem_zip, Array.getElem_replicate]
      exact h1 _
  unfold Gen.simd.v8.V8.scale_pow2
  simp only [a]
  have d : @Gen.simd.v8.V8.sub ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) t (t1_reals ks)) (@t1_v8 ℝ (t1_num tb) t (t1_reals (ks.map half))) =
      @t1_v8 ℝ (t1_num tb) t (t1_reals (ks.map fun k => k - half k)) := by
    refine ((@t1_v8_two ℝ (t1_num tb) t t _ _).2.1).trans ?_
    refine congrArg (@t1_v8 ℝ (t1_num tb) t) (congrArg Gen.outside.Packet.mk ?_)
    apply Array.ext
    · simp [t1_reals]
    · intro i a b
      simp only [t1_reals, Array.getElem_map, Array.getElem_zip, Int.cast_sub]
  rw [d, (t1_v8_pow2 tb g t (ks.map half) (by simpa using h) (by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Array.mem_map.1 hk; exact (hs j hj).1)).1,
    (t1_v8_pow2 tb g t (ks.map fun k => k - half k) (by simpa using h) (by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Array.mem_map.1 hk; exact (hs j hj).2)).1]
  refine congrArg (fun z => Gen.simd.v8.V8.mk (Gen.outside.Register.mk z) s) ?_
  apply Array.ext
  · simp [t1_v8, Gen.outside.Register.of, Gen.simd.v8.V8.mul, Gen.simd.v8.V8.with', Gen.outside.Instructions.u_mm512_mul_pd, Gen.outside.Register.with']
  · intro i a b
    have hi : i < ks.size := by simp at b; omega
    have m := hs ks[i] (Array.getElem_mem hi)
    simp only [t1_v8, Gen.outside.Register.of, Gen.simd.v8.V8.mul, Gen.simd.v8.V8.with', Gen.outside.Instructions.u_mm512_mul_pd, Gen.outside.Register.with',
      Array.getElem_map, Array.getElem_zip]
    refine congrArg Gen.outside.Lane.Number ?_
    show p.lanes[i]'_ * Real'.ofBits 52 1023 ((half ks[i] + 1023) * 2 ^ 52) * Real'.ofBits 52 1023 ((ks[i] - half ks[i] + 1023) * 2 ^ 52) = _
    rw [t1_ofBits_pow _ m.1.1 m.1.2, t1_ofBits_pow _ m.2.1 m.2.2, mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 2
    ring

/-- For whole numbers from `-2^51` to under `2^51`, the mask has the bit `63 - SHIFT` of each number, in two's complement, and is that of the packet. -/
theorem t1_v8_integer_bit_mask (s : Gen.outside.V4) (ks : Array ℤ) (h : ks.size = 8) (r : ∀ k ∈ ks, -2 ^ 51 ≤ k ∧ k < 2 ^ 51)
    (SHIFT : Int) (l : 0 ≤ SHIFT) (u : SHIFT ≤ 63) :
    @Gen.simd.v8.V8.integer_bit_mask ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s (t1_reals ks)) SHIFT =
        @t1_m8 ℝ (t1_num tb) s (@Gen.outside.Packet.integer_bit_mask ℝ (t1_num tb) (t1_reals ks) SHIFT) ∧
      @Gen.outside.Packet.integer_bit_mask ℝ (t1_num tb) (t1_reals ks) SHIFT =
        ⟨ks.map fun k => decide (k / 2 ^ (63 - SHIFT).toNat % 2 = 1)⟩ := by
  have packet : @Gen.outside.Packet.integer_bit_mask ℝ (t1_num tb) (t1_reals ks) SHIFT =
      ⟨ks.map fun k => decide (k / 2 ^ (63 - SHIFT).toNat % 2 = 1)⟩ := by
    refine congrArg Gen.outside.PacketMask.mk ?_
    simp only [t1_reals, Array.map_map]
    refine t1_map_congr _ _ _ fun k hk => ?_
    have q := r k hk
    show decide (Rs.bitAnd (Rs.shr (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (k : ℝ) % 18446744073709551616) (63 - SHIFT)) 1 = 1) = _
    rw [t1_satInt k (by omega) (by omega)]
    exact decide_eq_decide.2 (t1_moved_bit k SHIFT l u).2
  refine ⟨?_, packet⟩
  rw [packet, (@t1_v8_lanes ℝ (t1_num tb) s (t1_reals ks) ((t1_reals_size ks).trans h) SHIFT l u).2.2]
  refine congrArg (fun z => Gen.simd.v8.Mask.mk (@Gen.outside.packed ℝ (t1_num tb) z) s) ?_
  simp only [t1_reals, Array.map_map]
  refine t1_map_congr _ _ _ fun k hk => ?_
  have q := r k hk
  show decide ((tb ((k : ℝ) + (6755399441055744.0 : ℝ)) - tb (6755399441055744.0 : ℝ)) % 2 ^ 64 * 2 ^ SHIFT.toNat % 2 ^ 64 ≥ 2 ^ 63) = _
  rw [decide_eq_decide, t1_whole8 tb g k q.1 q.2, ← (t1_moved_bit k SHIFT l u).1]
  norm_num

/-- On eight positive normal doubles, `split_exponent` gives the numbers of the packet: a fraction from 1 to under 2 and a whole exponent
whose product `m * 2^e` is the number. -/
theorem t1_v8_split_exponent (s : Gen.outside.V4) (p : Gen.outside.Packet ℝ) (h : p.lanes.size = 8) (r : ∀ x ∈ p.lanes, t1_normal x) :
    @Gen.simd.v8.V8.to_array ℝ (t1_num tb) (@Gen.simd.v8.V8.split_exponent ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s p)).1 =
        (@Gen.outside.Packet.split_exponent ℝ (t1_num tb) p).1.lanes ∧
      (@Gen.simd.v8.V8.split_exponent ℝ (t1_num tb) (@t1_v8 ℝ (t1_num tb) s p)).2 =
        @t1_v8 ℝ (t1_num tb) s (@Gen.outside.Packet.split_exponent ℝ (t1_num tb) p).2 ∧
      ∀ (i : ℕ) (hi : i < p.lanes.size), ∃ (m : ℝ) (e : ℤ), (@Gen.outside.Packet.split_exponent ℝ (t1_num tb) p).1.lanes[i]? = some m ∧
        (@Gen.outside.Packet.split_exponent ℝ (t1_num tb) p).2.lanes[i]? = some (e : ℝ) ∧ 1 ≤ m ∧ m < 2 ∧ p.lanes[i] = m * (2 : ℝ) ^ e := by
  have e : p.lanes.size = (8 : Int).toNat := h
  have parts : ∀ x ∈ p.lanes, ∃ E m : ℕ, 1 ≤ E ∧ E ≤ 2046 ∧ m < 2 ^ 52 ∧ x = Real'.ofBits 52 1023 ((E : ℤ) * 2 ^ 52 + m) ∧ tb x = (E : ℤ) * 2 ^ 52 + m := by
    intro x hx
    obtain ⟨n, a, b, rfl⟩ := r x hx
    obtain ⟨E, m, c, d, f, rfl⟩ := t1_parts n a b
    exact ⟨E, m, c, d, f, rfl, g _ a b⟩
  refine ⟨?_, ?_, ?_⟩
  · show Array.map _ (Array.map _ (Array.zip (Array.map _ (Array.zip (Array.map _ p.lanes) (Array.replicate 8 _))) (Array.replicate 8 _))) = Array.map _ p.lanes
    rw [t1_const_right 8 _ _ _ (by simp [h]), t1_const_right 8 _ _ _ (by simp [h]), Array.map_map, Array.map_map, Array.map_map]
    refine t1_map_congr _ _ _ fun x _ => ?_
    show Real'.ofBits 52 1023 (Rs.bitOr (Rs.bitAnd (tb x) (4503599627370495 % 18446744073709551616)) (4607182418800017408 % 18446744073709551616)) =
      Real'.ofBits 52 1023 (Rs.bitOr (Rs.bitAnd (tb x) 4503599627370495) 4607182418800017408)
    norm_num
  · refine congrArg (fun z => Gen.simd.v8.V8.mk z s) ?_
    simp only [Gen.simd.v8.V8.splat_like, Gen.simd.v8.V8.with', t1_v8, Gen.outside.Register.of,
      Gen.outside.Instructions.u_mm512_set1_pd, Gen.outside.Instructions.u_mm512_set1_epi64, Gen.outside.Instructions.u_mm512_castpd_si512,
      Gen.outside.Instructions.u_mm512_castsi512_pd, Gen.outside.Instructions.u_mm512_srli_epi64, Gen.outside.Instructions.u_mm512_add_epi64,
      Gen.outside.Instructions.u_mm512_sub_epi64, Gen.outside.Instructions.u_mm512_sub_pd, t1_all, t1_right _ _ _ _ _ e, t1_left _ _ _ _ _ e]
    refine congrArg Gen.outside.Register.mk ?_
    simp only [Gen.outside.Packet.split_exponent, Gen.outside.Packet.each, Array.map_map]
    refine t1_map_congr _ _ _ fun x hx => ?_
    refine congrArg Gen.outside.Lane.Number ?_
    obtain ⟨E, m, c, d, f, -, t⟩ := parts x hx
    show Real'.ofBits 52 1023 ((tb (6755399441055744.0 : ℝ) + (Rs.shr (tb x) 52 - 1023 % 18446744073709551616) % 18446744073709551616) % 18446744073709551616) -
      (6755399441055744.0 : ℝ) = ((Rs.shr (tb x) 52 - 1023 : ℤ) : ℝ)
    rw [t, t1_shifter tb g, (t1_split E m c d f).2.1, show (1023 : ℤ) % 18446744073709551616 = 1023 by norm_num]
    exact t1_exponent_back E c d
  · intro i hi
    obtain ⟨E, m, c, d, f, v, t⟩ := parts p.lanes[i] (Array.getElem_mem hi)
    obtain ⟨a1, a2, a3⟩ := t1_split E m c d f
    refine ⟨((m : ℝ) + 2 ^ 52) * 2 ^ (-52 : ℤ), (E : ℤ) - 1023, ?_, ?_, (t1_fraction m f).1, (t1_fraction m f).2, v.trans a3⟩
    · simp only [Gen.outside.Packet.split_exponent, Gen.outside.Packet.each, Array.getElem?_map, Array.getElem?_eq_getElem hi, Option.map_some]
      refine congrArg some ?_
      show Real'.ofBits 52 1023 (Rs.bitOr (Rs.bitAnd (tb p.lanes[i]) 4503599627370495) 4607182418800017408) = _
      rw [t, a1]
    · simp only [Gen.outside.Packet.split_exponent, Gen.outside.Packet.each, Array.getElem?_map, Array.getElem?_eq_getElem hi, Option.map_some]
      refine congrArg some ?_
      show ((Rs.shr (tb p.lanes[i]) 52 - 1023 : ℤ) : ℝ) = _
      rw [t, a2]

end

end ProjModel.T1V8Bits
