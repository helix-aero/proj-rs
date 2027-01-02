import ProjProofs.Core.T1Bits
import ProjProofs.Core.T1V4

/-! # AVX2: whole numbers and exponents through the 64 bits of a lane -/

set_option linter.unusedSectionVars false

namespace ProjModel.T1V4Bits

open T1Lanes T1Bits T1V4

section any_number
variable {α : Type} [Num α]

/-- What the integer instructions leave in each lane of four numbers, for any bits the numbers may have: sums, shifts and masks modulo `2^64`. -/
theorem t1_v4_lanes (s : Gen.outside.V3) (p : Gen.outside.Packet α) (h : p.lanes.size = 4) (SHIFT : Int) :
    Gen.simd.v4.V4.integer_bits (α := α) (t1_v4 s p) =
        ⟨p.lanes.map fun x => .Bits ((Num.toBits (x + (6755399441055744.0 : α)) - Num.toBits (6755399441055744.0 : α)) % 2 ^ 64)⟩ ∧
      Gen.simd.v4.V4.pow2 (α := α) (t1_v4 s p) =
        ⟨⟨p.lanes.map fun x => .Bits ((((Num.toBits (x + (6755399441055744.0 : α)) - Num.toBits (6755399441055744.0 : α)) % 2 ^ 64 + 1023) % 2 ^ 64) * 2 ^ 52 % 2 ^ 64)⟩, s⟩ ∧
      Gen.simd.v4.V4.integer_bit_mask (α := α) (t1_v4 s p) SHIFT =
        ⟨⟨p.lanes.map fun x => .Bits ((Num.toBits (x + (6755399441055744.0 : α)) - Num.toBits (6755399441055744.0 : α)) % 2 ^ 64 * 2 ^ SHIFT.toNat % 2 ^ 64)⟩, s⟩ := by
  have e : p.lanes.size = (4 : Int).toNat := h
  have b : Gen.simd.v4.V4.integer_bits (α := α) (t1_v4 s p) =
      ⟨p.lanes.map fun x => .Bits ((Num.toBits (x + (6755399441055744.0 : α)) - Num.toBits (6755399441055744.0 : α)) % 18446744073709551616)⟩ := by
    simp only [Gen.simd.v4.V4.integer_bits, Gen.simd.v4.V4.splat_like, Gen.simd.v4.V4.add, Gen.simd.v4.V4.with', t1_v4, Gen.outside.Register.of,
      Gen.outside.Instructions.u_mm256_set1_pd, Gen.outside.Instructions.u_mm256_castpd_si256, Gen.outside.Instructions.u_mm256_add_pd,
      Gen.outside.Instructions.u_mm256_sub_epi64, t1_right _ _ _ _ _ e]
    rfl
  refine ⟨b.trans ?_, ?_, ?_⟩
  · norm_num
  · unfold Gen.simd.v4.V4.pow2
    rw [b]
    simp only [Gen.simd.v4.V4.with', Gen.outside.Instructions.u_mm256_set1_epi64x, Gen.outside.Instructions.u_mm256_castsi256_pd,
      Gen.outside.Instructions.u_mm256_add_epi64, Gen.outside.Instructions.u_mm256_slli_epi64, Gen.outside.shifted_left, t1_right _ _ _ _ _ e, t1_all]
    rfl
  · unfold Gen.simd.v4.V4.integer_bit_mask
    rw [b]
    simp only [Gen.simd.v4.V4.mask, Gen.outside.Instructions.u_mm256_castsi256_pd, Gen.outside.Instructions.u_mm256_slli_epi64, Gen.outside.shifted_left, t1_all]
    rfl

end any_number

noncomputable section

variable (tb : ℝ → Int) (g : t1_good tb)
include g

private theorem t1_whole (k : ℤ) (l : -2 ^ 51 ≤ k) (u : k < 2 ^ 51) :
    (tb ((k : ℝ) + (6755399441055744.0 : ℝ)) - tb (6755399441055744.0 : ℝ)) % 2 ^ 64 = k % 18446744073709551616 := by
  rw [t1_shifter_bits tb g k l u, t1_shifter tb g]; norm_num

/-- `integer_bits` of whole numbers from `-2^51` to under `2^51` is these numbers as 64-bit integers, in two's complement. -/
theorem t1_v4_integer_bits (s : Gen.outside.V3) (ks : Array ℤ) (h : ks.size = 4) (r : ∀ k ∈ ks, -2 ^ 51 ≤ k ∧ k < 2 ^ 51) :
    @Gen.simd.v4.V4.integer_bits ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s (t1_reals ks)) =
      ⟨ks.map fun k => .Bits (k % 18446744073709551616)⟩ := by
  refine ((@t1_v4_lanes ℝ (t1_num tb) s (t1_reals ks) ((t1_reals_size ks).trans h) 0).1).trans ?_
  simp only [t1_reals, Array.map_map]
  refine congrArg Gen.outside.Register.mk (t1_map_congr _ _ _ fun k hk => ?_)
  exact congrArg Gen.outside.Lane.Bits (t1_whole tb g k (r k hk).1 (r k hk).2)

/-- `pow2` of whole numbers from -1022 to 1023 is `2^k`, by the exponent field alone. -/
theorem t1_v4_pow2 (s : Gen.outside.V3) (ks : Array ℤ) (h : ks.size = 4) (r : ∀ k ∈ ks, -1022 ≤ k ∧ k ≤ 1023) :
    @Gen.simd.v4.V4.pow2 ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s (t1_reals ks)) = ⟨⟨ks.map fun k => .Bits ((k + 1023) * 2 ^ 52)⟩, s⟩ ∧
      @Gen.simd.v4.V4.to_array ℝ (t1_num tb) (@Gen.simd.v4.V4.pow2 ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s (t1_reals ks))) =
        ks.map fun k => (2 : ℝ) ^ k := by
  have a : @Gen.simd.v4.V4.pow2 ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s (t1_reals ks)) = ⟨⟨ks.map fun k => .Bits ((k + 1023) * 2 ^ 52)⟩, s⟩ := by
    refine ((@t1_v4_lanes ℝ (t1_num tb) s (t1_reals ks) ((t1_reals_size ks).trans h) 0).2.1).trans ?_
    simp only [t1_reals, Array.map_map]
    refine congrArg (fun z => Gen.simd.v4.V4.mk (Gen.outside.Register.mk z) s) (t1_map_congr _ _ _ fun k hk => ?_)
    refine congrArg Gen.outside.Lane.Bits ?_
    have q := r k hk
    refine (congrArg (fun z => (z + 1023) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64) (t1_whole tb g k (by omega) (by omega))).trans ?_
    show (k % 18446744073709551616 + 1023) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64 = _
    omega
  refine ⟨a, ?_⟩
  rw [a]
  show (ks.map _).map _ = _
  rw [Array.map_map]
  exact t1_map_congr _ _ _ fun k hk => t1_ofBits_pow k (r k hk).1 (r k hk).2

/-- `scale_pow2` does what the packet does, and gives `x * 2^k` for every whole `k` from -2044 to 2046: the two halves stay in the range of one exponent. -/
theorem t1_v4_scale_pow2 (s t : Gen.outside.V3) (p : Gen.outside.Packet ℝ) (ks : Array ℤ) (hp : p.lanes.size = 4) (h : ks.size = 4)
    (r : ∀ k ∈ ks, -2044 ≤ k ∧ k ≤ 2046) :
    @Gen.simd.v4.V4.scale_pow2 ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s p) (@t1_v4 ℝ (t1_num tb) t (t1_reals ks)) =
        @t1_v4 ℝ (t1_num tb) s (@Gen.outside.Packet.scale_pow2 ℝ (t1_num tb) p (t1_reals ks)) ∧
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
  have a : @Gen.simd.v4.V4.round ℝ (t1_num tb) (@Gen.simd.v4.V4.mul ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) t (t1_reals ks))
      (@Gen.simd.v4.V4.splat_like ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s p) (0.5 : ℝ))) = @t1_v4 ℝ (t1_num tb) t (t1_reals (ks.map half)) := by
    rw [(@t1_v4_remake ℝ (t1_num tb) s p hp (0.5 : ℝ) #[] (@t1_v4 ℝ (t1_num tb) s p) (@t1_m4 ℝ (t1_num tb) s ⟨#[]⟩) ⟨#[]⟩).1]
    refine (congrArg (@Gen.simd.v4.V4.round ℝ (t1_num tb)) (@t1_v4_two ℝ (t1_num tb) t s _ _).2.2.1).trans ?_
    refine ((@t1_v4_one ℝ (t1_num tb) t t t _ ⟨#[]⟩ ⟨#[]⟩).2.2.1).trans ?_
    refine congrArg (@t1_v4 ℝ (t1_num tb) t) (congrArg Gen.outside.Packet.mk ?_)
    apply Array.ext
    · simp [Gen.outside.Packet.mul, Gen.outside.Packet.with', Gen.outside.Packet.splat_like, t1_reals, hp, h]
    · intro i a b
      simp only [Gen.outside.Packet.mul, Gen.outside.Packet.with', Gen.outside.Packet.splat_like, t1_reals, Array.getElem_map,
        Array.getElem_zip, Array.getElem_replicate]
      exact h1 _
  unfold Gen.simd.v4.V4.scale_pow2
  simp only [a]
  have d : @Gen.simd.v4.V4.sub ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) t (t1_reals ks)) (@t1_v4 ℝ (t1_num tb) t (t1_reals (ks.map half))) =
      @t1_v4 ℝ (t1_num tb) t (t1_reals (ks.map fun k => k - half k)) := by
    refine ((@t1_v4_two ℝ (t1_num tb) t t _ _).2.1).trans ?_
    refine congrArg (@t1_v4 ℝ (t1_num tb) t) (congrArg Gen.outside.Packet.mk ?_)
    apply Array.ext
    · simp [t1_reals]
    · intro i a b
      simp only [t1_reals, Array.getElem_map, Array.getElem_zip, Int.cast_sub]
  rw [d, (t1_v4_pow2 tb g t (ks.map half) (by simpa using h) (by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Array.mem_map.1 hk; exact (hs j hj).1)).1,
    (t1_v4_pow2 tb g t (ks.map fun k => k - half k) (by simpa using h) (by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Array.mem_map.1 hk; exact (hs j hj).2)).1]
  refine congrArg (fun z => Gen.simd.v4.V4.mk (Gen.outside.Register.mk z) s) ?_
  apply Array.ext
  · simp [t1_v4, Gen.outside.Register.of, Gen.simd.v4.V4.mul, Gen.simd.v4.V4.with', Gen.outside.Instructions.u_mm256_mul_pd, Gen.outside.Register.with']
  · intro i a b
    have hi : i < ks.size := by simp at b; omega
    have m := hs ks[i] (Array.getElem_mem hi)
    simp only [t1_v4, Gen.outside.Register.of, Gen.simd.v4.V4.mul, Gen.simd.v4.V4.with', Gen.outside.Instructions.u_mm256_mul_pd, Gen.outside.Register.with',
      Array.getElem_map, Array.getElem_zip]
    refine congrArg Gen.outside.Lane.Number ?_
    show p.lanes[i]'_ * Real'.ofBits 52 1023 ((half ks[i] + 1023) * 2 ^ 52) * Real'.ofBits 52 1023 ((ks[i] - half ks[i] + 1023) * 2 ^ 52) = _
    rw [t1_ofBits_pow _ m.1.1 m.1.2, t1_ofBits_pow _ m.2.1 m.2.2, mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 2
    ring

/-- For whole numbers from `-2^51` to under `2^51`, the mask has the bit `63 - SHIFT` of each number, in two's complement, and is that of the packet. -/
theorem t1_v4_integer_bit_mask (s : Gen.outside.V3) (ks : Array ℤ) (h : ks.size = 4) (r : ∀ k ∈ ks, -2 ^ 51 ≤ k ∧ k < 2 ^ 51)
    (SHIFT : Int) (l : 0 ≤ SHIFT) (u : SHIFT ≤ 63) :
    @t1_high ℝ (t1_num tb) (@Gen.simd.v4.V4.integer_bit_mask ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s (t1_reals ks)) SHIFT) =
        @Gen.outside.Packet.integer_bit_mask ℝ (t1_num tb) (t1_reals ks) SHIFT ∧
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
  rw [packet, (@t1_v4_lanes ℝ (t1_num tb) s (t1_reals ks) ((t1_reals_size ks).trans h) SHIFT).2.2]
  refine congrArg Gen.outside.PacketMask.mk ?_
  simp only [t1_reals, Array.map_map]
  refine t1_map_congr _ _ _ fun k hk => ?_
  have q := r k hk
  show decide ((tb ((k : ℝ) + (6755399441055744.0 : ℝ)) - tb (6755399441055744.0 : ℝ)) % 2 ^ 64 * 2 ^ SHIFT.toNat % 2 ^ 64 ≥ 9223372036854775808) = _
  rw [decide_eq_decide, t1_whole tb g k q.1 q.2, ← (t1_moved_bit k SHIFT l u).1]
  norm_num

/-- On four positive normal doubles, `split_exponent` gives the numbers of the packet: a fraction from 1 to under 2 and a whole exponent
whose product `m * 2^e` is the number. -/
theorem t1_v4_split_exponent (s : Gen.outside.V3) (p : Gen.outside.Packet ℝ) (h : p.lanes.size = 4) (r : ∀ x ∈ p.lanes, t1_normal x) :
    @Gen.simd.v4.V4.to_array ℝ (t1_num tb) (@Gen.simd.v4.V4.split_exponent ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s p)).1 =
        (@Gen.outside.Packet.split_exponent ℝ (t1_num tb) p).1.lanes ∧
      (@Gen.simd.v4.V4.split_exponent ℝ (t1_num tb) (@t1_v4 ℝ (t1_num tb) s p)).2 =
        @t1_v4 ℝ (t1_num tb) s (@Gen.outside.Packet.split_exponent ℝ (t1_num tb) p).2 ∧
      ∀ (i : ℕ) (hi : i < p.lanes.size), ∃ (m : ℝ) (e : ℤ), (@Gen.outside.Packet.split_exponent ℝ (t1_num tb) p).1.lanes[i]? = some m ∧
        (@Gen.outside.Packet.split_exponent ℝ (t1_num tb) p).2.lanes[i]? = some (e : ℝ) ∧ 1 ≤ m ∧ m < 2 ∧ p.lanes[i] = m * (2 : ℝ) ^ e := by
  have e : p.lanes.size = (4 : Int).toNat := h
  have parts : ∀ x ∈ p.lanes, ∃ E m : ℕ, 1 ≤ E ∧ E ≤ 2046 ∧ m < 2 ^ 52 ∧ x = Real'.ofBits 52 1023 ((E : ℤ) * 2 ^ 52 + m) ∧ tb x = (E : ℤ) * 2 ^ 52 + m := by
    intro x hx
    obtain ⟨n, a, b, rfl⟩ := r x hx
    obtain ⟨E, m, c, d, f, rfl⟩ := t1_parts n a b
    exact ⟨E, m, c, d, f, rfl, g _ a b⟩
  refine ⟨?_, ?_, ?_⟩
  · show Array.map _ (Array.map _ (Array.zip (Array.map _ (Array.zip (Array.map _ p.lanes) (Array.replicate 4 _))) (Array.replicate 4 _))) = Array.map _ p.lanes
    rw [t1_const_right 4 _ _ _ (by simp [h]), t1_const_right 4 _ _ _ (by simp [h]), Array.map_map, Array.map_map, Array.map_map]
    refine t1_map_congr _ _ _ fun x _ => ?_
    show Real'.ofBits 52 1023 (Rs.bitOr (Rs.bitAnd (tb x) (4503599627370495 % 18446744073709551616)) (4607182418800017408 % 18446744073709551616)) =
      Real'.ofBits 52 1023 (Rs.bitOr (Rs.bitAnd (tb x) 4503599627370495) 4607182418800017408)
    norm_num
  · refine congrArg (fun z => Gen.simd.v4.V4.mk z s) ?_
    simp only [Gen.simd.v4.V4.splat_like, Gen.simd.v4.V4.with', t1_v4, Gen.outside.Register.of,
      Gen.outside.Instructions.u_mm256_set1_pd, Gen.outside.Instructions.u_mm256_set1_epi64x, Gen.outside.Instructions.u_mm256_castpd_si256,
      Gen.outside.Instructions.u_mm256_castsi256_pd, Gen.outside.Instructions.u_mm256_srli_epi64, Gen.outside.Instructions.u_mm256_add_epi64,
      Gen.outside.Instructions.u_mm256_sub_epi64, Gen.outside.Instructions.u_mm256_sub_pd, t1_all, t1_right _ _ _ _ _ e, t1_left _ _ _ _ _ e]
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

/-- `and`, `or` and `not` of masks whose lanes hold any 64 bits, those of `integer_bit_mask` among them, are read as those of the packet. -/
theorem t1_m4_bits {α : Type} [Num α] (m n : Gen.simd.v4.Mask α) (h : m.lanes.lanes.size = 4) (k : n.lanes.lanes.size = 4)
    (a : ∀ l ∈ m.lanes.lanes, ∃ b : ℕ, l = .Bits (b : ℤ) ∧ b < 2 ^ 64) (b : ∀ l ∈ n.lanes.lanes, ∃ b : ℕ, l = .Bits (b : ℤ) ∧ b < 2 ^ 64) :
    t1_high (Gen.simd.v4.Mask.and (α := α) m n) = Gen.outside.PacketMask.and (α := α) (t1_high m) (t1_high n) ∧
      t1_high (Gen.simd.v4.Mask.or (α := α) m n) = Gen.outside.PacketMask.or (α := α) (t1_high m) (t1_high n) ∧
      t1_high (Gen.simd.v4.Mask.not (α := α) m) = Gen.outside.PacketMask.not (α := α) (t1_high m) := by
  have hi : ∀ x : ℕ, Gen.outside.Lane.high (α := α) (.Bits (x : ℤ)) = decide (2 ^ 63 ≤ x) := by
    intro x
    refine decide_eq_decide.2 ?_
    show (x : ℤ) ≥ 9223372036854775808 ↔ _
    omega
  refine ⟨congrArg Gen.outside.PacketMask.mk ?_, congrArg Gen.outside.PacketMask.mk ?_, congrArg Gen.outside.PacketMask.mk ?_⟩
  · apply Array.ext
    · simp [t1_high, Gen.simd.v4.Mask.and, Gen.simd.v4.Mask.with', Gen.outside.Instructions.u_mm256_and_pd, Gen.outside.Register.with']
    · intro i p q
      have i1 : i < m.lanes.lanes.size := by simp [t1_high] at q; omega
      obtain ⟨x, hx, lx⟩ := a _ (Array.getElem_mem i1)
      obtain ⟨y, hy, ly⟩ := b _ (Array.getElem_mem (show i < n.lanes.lanes.size by omega))
      simp only [t1_high, Gen.simd.v4.Mask.and, Gen.simd.v4.Mask.with', Gen.outside.Instructions.u_mm256_and_pd, Gen.outside.Register.with',
        Array.getElem_map, Array.getElem_zip, hx, hy, hi]
      refine (hi (x &&& y)).trans ?_
      simp only [(t1_high_bits x y lx ly).1, Bool.decide_and]
  · apply Array.ext
    · simp [t1_high, Gen.simd.v4.Mask.or, Gen.simd.v4.Mask.with', Gen.outside.Instructions.u_mm256_or_pd, Gen.outside.Register.with']
    · intro i p q
      have i1 : i < m.lanes.lanes.size := by simp [t1_high] at q; omega
      obtain ⟨x, hx, lx⟩ := a _ (Array.getElem_mem i1)
      obtain ⟨y, hy, ly⟩ := b _ (Array.getElem_mem (show i < n.lanes.lanes.size by omega))
      simp only [t1_high, Gen.simd.v4.Mask.or, Gen.simd.v4.Mask.with', Gen.outside.Instructions.u_mm256_or_pd, Gen.outside.Register.with',
        Array.getElem_map, Array.getElem_zip, hx, hy, hi]
      refine (hi (x ||| y)).trans ?_
      simp only [(t1_high_bits x y lx ly).2.1, Bool.decide_or]
  · have e : (Gen.outside.Instructions.u_mm256_cmp_pd (α := α) m.simd.avx (Gen.outside.Instructions.u_mm256_setzero_pd (α := α) m.simd.avx)
        (Gen.outside.Instructions.u_mm256_setzero_pd (α := α) m.simd.avx) (Gen.outside.u_CMP_TRUE_UQ (α := α))).lanes =
        Array.replicate 4 (Gen.outside.Lane.Bits (Gen.outside.ONES (α := α))) := t1_ones_lanes 4 _
    apply Array.ext
    · simp [t1_high, Gen.simd.v4.Mask.not, Gen.simd.v4.Mask.with', Gen.outside.Instructions.u_mm256_xor_pd, Gen.outside.Register.with', e, h]
    · intro i p q
      have i1 : i < m.lanes.lanes.size := by simp [t1_high] at q; omega
      obtain ⟨x, hx, lx⟩ := a _ (Array.getElem_mem i1)
      simp only [t1_high, Gen.simd.v4.Mask.not, Gen.simd.v4.Mask.with', Gen.outside.Instructions.u_mm256_xor_pd, Gen.outside.Register.with',
        Array.getElem_map, Array.getElem_zip, hx, hi, e, Array.getElem_replicate]
      refine (hi (x ^^^ 18446744073709551615)).trans ?_
      simp only [(t1_flip_bits x lx).1, decide_not]

end ProjModel.T1V4Bits
