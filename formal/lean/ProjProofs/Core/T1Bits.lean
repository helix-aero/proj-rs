import ProjProofs.Core.T1Lanes

/-! # The bits of a lane: whole numbers, exponents and fractions in 64 bits -/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 3000

namespace ProjModel.T1Bits

open T1Lanes

noncomputable section

def t1_good (tb : ℝ → Int) : Prop :=
  ∀ n : Int, 2 ^ 52 ≤ n → n < 2047 * 2 ^ 52 → tb (Real'.ofBits 52 1023 n) = n

def t1_normal (x : ℝ) : Prop := ∃ n : Int, 2 ^ 52 ≤ n ∧ n < 2047 * 2 ^ 52 ∧ x = Real'.ofBits 52 1023 n

@[reducible] def t1_num (tb : ℝ → Int) : Num ℝ := { (inferInstance : Num ℝ) with toBits := tb }

def t1_reals (ks : Array ℤ) : Gen.outside.Packet ℝ := ⟨ks.map fun k : ℤ => (k : ℝ)⟩

theorem t1_reals_size (ks : Array ℤ) : (t1_reals ks).lanes.size = ks.size := by simp [t1_reals]

theorem t1_ofBits (E m : ℕ) (h1 : 1 ≤ E) (h2 : E ≤ 2046) (h3 : m < 2 ^ 52) :
    Real'.ofBits 52 1023 ((E : ℤ) * 2 ^ 52 + m) = ((m : ℝ) + 2 ^ 52) * 2 ^ ((E : ℤ) - 1023 - 52) := by
  have e : ((E : ℤ) * 2 ^ 52 + m).toNat = E * 2 ^ 52 + m := by omega
  have a : (E * 2 ^ 52 + m) % 2 ^ 52 = m := by omega
  have b : (E * 2 ^ 52 + m) / 2 ^ 52 = E := by omega
  have c : E % (2 * 1023 + 2) = E := by omega
  have d : E / (2 * 1023 + 2) % 2 = 0 := by omega
  unfold Real'.ofBits
  simp only [e, a, b, c, d]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem t1_parts (n : Int) (l : 2 ^ 52 ≤ n) (u : n < 2047 * 2 ^ 52) :
    ∃ E m : ℕ, 1 ≤ E ∧ E ≤ 2046 ∧ m < 2 ^ 52 ∧ n = (E : ℤ) * 2 ^ 52 + m :=
  ⟨(n / 2 ^ 52).toNat, (n % 2 ^ 52).toNat, by omega, by omega, by omega, by omega⟩

theorem t1_below (E m E' m' : ℕ) (h : m < 2 ^ 52) (l : E < E') :
    ((m : ℝ) + 2 ^ 52) * 2 ^ ((E : ℤ) - 1023 - 52) < ((m' : ℝ) + 2 ^ 52) * 2 ^ ((E' : ℤ) - 1023 - 52) := by
  have hm : (m : ℝ) < 2 ^ 52 := by exact_mod_cast h
  have p : (0 : ℝ) < 2 ^ ((E : ℤ) - 1023 - 52) := by positivity
  calc ((m : ℝ) + 2 ^ 52) * 2 ^ ((E : ℤ) - 1023 - 52) < (2 ^ 52 * 2) * 2 ^ ((E : ℤ) - 1023 - 52) := by
        apply mul_lt_mul_of_pos_right _ p; linarith
    _ = 2 ^ 52 * 2 ^ ((E : ℤ) + 1 - 1023 - 52) := by
        rw [show (E : ℤ) + 1 - 1023 - 52 = ((E : ℤ) - 1023 - 52) + 1 by ring, zpow_add₀ (by norm_num)]; ring
    _ ≤ 2 ^ 52 * 2 ^ ((E' : ℤ) - 1023 - 52) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply zpow_le_zpow_right₀ (by norm_num); omega
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ m' := by positivity
        linarith

/-- Two positive normal doubles with other bits are other numbers: a reading of the bits exists. -/
theorem t1_good_exists : ∃ tb, t1_good tb := by
  classical
  refine ⟨fun x => if h : ∃ n : Int, 2 ^ 52 ≤ n ∧ n < 2047 * 2 ^ 52 ∧ x = Real'.ofBits 52 1023 n then h.choose else 0, ?_⟩
  intro n l u
  have h : ∃ k : Int, 2 ^ 52 ≤ k ∧ k < 2047 * 2 ^ 52 ∧ Real'.ofBits 52 1023 n = Real'.ofBits 52 1023 k := ⟨n, l, u, rfl⟩
  simp only [dite_eq_left h]
  obtain ⟨l', u', e⟩ := h.choose_spec
  generalize h.choose = k at l' u' e
  obtain ⟨E, m, a, b, c, rfl⟩ := t1_parts n l u
  obtain ⟨E', m', a', b', c', rfl⟩ := t1_parts k l' u'
  rw [t1_ofBits E m a b c, t1_ofBits E' m' a' b' c'] at e
  rcases lt_trichotomy E E' with q | q | q
  · exact absurd e (ne_of_lt (t1_below E m E' m' c q))
  · subst q
    have p : (2 : ℝ) ^ ((E : ℤ) - 1023 - 52) ≠ 0 := by positivity
    have := mul_right_cancel₀ p e
    have : (m : ℝ) = m' := by linarith
    have : m = m' := by exact_mod_cast this
    rw [this]
  · exact absurd e (ne_of_gt (t1_below E' m' E m c' q))

theorem t1_shifted (k : ℤ) (l : -2 ^ 51 ≤ k) (u : k < 2 ^ 51) :
    Real'.ofBits 52 1023 (4843621399236968448 + k) = (k : ℝ) + (6755399441055744.0 : ℝ) := by
  have q : (4843621399236968448 + k : ℤ) = ((1075 : ℕ) : ℤ) * 2 ^ 52 + ((2 ^ 51 + k).toNat : ℕ) := by omega
  rw [q, t1_ofBits 1075 _ (by norm_num) (by norm_num) (by omega)]
  have w : (((2 ^ 51 + k).toNat : ℕ) : ℝ) = 2 ^ 51 + k := by
    have : (((2 ^ 51 + k).toNat : ℕ) : ℤ) = 2 ^ 51 + k := by omega
    exact_mod_cast this
  rw [w]; norm_num; ring

theorem t1_shifter_bits (tb : ℝ → Int) (g : t1_good tb) (k : ℤ) (l : -2 ^ 51 ≤ k) (u : k < 2 ^ 51) :
    tb ((k : ℝ) + (6755399441055744.0 : ℝ)) = 4843621399236968448 + k := by
  rw [← t1_shifted k l u]
  exact g _ (by omega) (by omega)

theorem t1_shifter (tb : ℝ → Int) (g : t1_good tb) : tb (6755399441055744.0 : ℝ) = 4843621399236968448 := by
  have := t1_shifter_bits tb g 0 (by norm_num) (by norm_num)
  simpa using this

theorem t1_ofBits_pow (k : ℤ) (l : -1022 ≤ k) (u : k ≤ 1023) : Real'.ofBits 52 1023 ((k + 1023) * 2 ^ 52) = (2 : ℝ) ^ k := by
  have q : ((k + 1023) * 2 ^ 52 : ℤ) = (((k + 1023).toNat : ℕ) : ℤ) * 2 ^ 52 + ((0 : ℕ) : ℤ) := by omega
  rw [q, t1_ofBits _ 0 (by omega) (by omega) (by norm_num)]
  rw [show (((k + 1023).toNat : ℕ) : ℤ) - 1023 - 52 = k - 52 by omega, zpow_sub₀ (by norm_num)]
  norm_num
  field_simp

theorem t1_toInt (k : ℤ) : (Num.toInt (k : ℝ) : Int) = k := by
  show (if (0 : ℝ) ≤ (k : ℝ) then ⌊(k : ℝ)⌋ else ⌈(k : ℝ)⌉) = k
  simp

theorem t1_satInt (k : ℤ) (l : -2 ^ 63 ≤ k) (u : k < 2 ^ 63) : Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (k : ℝ) = k := by
  simp only [Rs.satInt, t1_toInt]
  split
  · omega
  · split <;> omega

theorem t1_biased (k : ℤ) (l : -1022 ≤ k) (u : k ≤ 1023) :
    (k % 18446744073709551616 + 1023) % 18446744073709551616 * 2 ^ (52 : ℤ).toNat % 18446744073709551616 = (k + 1023) * 2 ^ 52 := by
  have : (k % 18446744073709551616 + 1023) % 18446744073709551616 = k + 1023 := by omega
  rw [this, show (52 : ℤ).toNat = 52 from rfl]
  omega

theorem t1_power_of_two (k : ℤ) (l : -1022 ≤ k) (u : k ≤ 1023) : Gen.outside.power_of_two (α := ℝ) (k : ℝ) = (2 : ℝ) ^ k := by
  unfold Gen.outside.power_of_two
  rw [t1_satInt k (by omega) (by omega), ← t1_ofBits_pow k l u]
  refine congrArg (Real'.ofBits 52 1023) ?_
  show (k % 18446744073709551616 + 1023) * 2 ^ (52 : ℤ).toNat % 18446744073709551616 = _
  rw [show (52 : ℤ).toNat = 52 from rfl]
  omega

theorem t1_half (k : ℤ) : ∃ h : ℤ, Gen.outside.round_even (α := ℝ) ((k : ℝ) * (0.5 : ℝ)) = h ∧ 2 * h - 1 ≤ k ∧ k ≤ 2 * h + 1 := by
  have fl : ⌊(k : ℝ) * (0.5 : ℝ)⌋ = k / 2 := by
    rw [show (k : ℝ) * (0.5 : ℝ) = (k : ℝ) / ((2 : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast Int.floor_div_natCast (k : ℝ) 2 |>.trans (by simp)
  unfold Gen.outside.round_even
  simp only [num_floor, fl]
  have key : ∃ h : ℤ, (if (k : ℝ) * (0.5 : ℝ) - ((k / 2 : ℤ) : ℝ) < (0.5 : ℝ) then ((k / 2 : ℤ) : ℝ) else
      (if (k : ℝ) * (0.5 : ℝ) - ((k / 2 : ℤ) : ℝ) > (0.5 : ℝ) then (((k / 2 : ℤ) : ℝ) + (1.0 : ℝ)) else
        (if (Int.tmod (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) ((k / 2 : ℤ) : ℝ)) (2 : Int)) = (0 : Int) then ((k / 2 : ℤ) : ℝ) else
          (((k / 2 : ℤ) : ℝ) + (1.0 : ℝ))))) = (h : ℝ) ∧ (h = k / 2 ∨ h = k / 2 + 1 ∧ k % 2 = 1) := by
    rcases Int.emod_two_eq_zero_or_one k with e | e
    · refine ⟨k / 2, ?_, Or.inl rfl⟩
      have : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by
        have : k = 2 * (k / 2) := by omega
        exact_mod_cast this
      rw [ite_eq_left]
      rw [show (k : ℝ) * (0.5 : ℝ) - ((k / 2 : ℤ) : ℝ) = 0 by linarith]; norm_num
    · split
      · exact ⟨k / 2, rfl, Or.inl rfl⟩
      · split
        · exact ⟨k / 2 + 1, by push_cast; norm_num, Or.inr ⟨rfl, e⟩⟩
        · split
          · exact ⟨k / 2, rfl, Or.inl rfl⟩
          · exact ⟨k / 2 + 1, by push_cast; norm_num, Or.inr ⟨rfl, e⟩⟩
  obtain ⟨h, e, o⟩ := key
  refine ⟨h, ?_, by omega, by omega⟩
  refine (congrArg (fun z => Num.copysign z _) e).trans ?_
  rw [num_copysign]
  split
  · rename_i n
    have : k < 0 := by
      have : (k : ℝ) < 0 := by linarith
      exact_mod_cast this
    have : h ≤ 0 := by omega
    have : (h : ℝ) ≤ 0 := by exact_mod_cast this
    rw [abs_of_nonpos this, neg_neg]
  · rename_i n
    have : 0 ≤ k := by
      have : (0 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have : 0 ≤ h := by omega
    have : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
    rw [abs_of_nonneg this]

/-- The bit of a whole number that a shift brings to the highest place. -/
theorem t1_moved (w s : ℕ) (hs : s ≤ 63) : 2 ^ 63 ≤ w * 2 ^ s % 2 ^ 64 ↔ w / 2 ^ (63 - s) % 2 = 1 := by
  have a : (2 : ℕ) ^ 64 = 2 ^ (63 - s) * 2 * 2 ^ s := by rw [← pow_succ, ← pow_add]; congr 1; omega
  have b : (2 : ℕ) ^ 63 = 2 ^ (63 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  rw [a, b, Nat.mul_mod_mul_right, Nat.mul_le_mul_right_iff (by positivity), Nat.mod_mul]
  have c := Nat.mod_lt w (show 0 < 2 ^ (63 - s) by positivity)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ (63 - s)) with e | e <;> rw [e]
  · simp only [mul_zero, add_zero, zero_ne_one, iff_false, not_le]; exact c
  · simp

theorem t1_bit_wrap (k : ℤ) (t : ℕ) (h : t ≤ 63) : k % 18446744073709551616 / 2 ^ t % 2 = k / 2 ^ t % 2 := by
  have e : (18446744073709551616 : ℤ) = 2 ^ t * (2 * 2 ^ (63 - t)) := by
    rw [← pow_succ', ← pow_add, show t + (63 - t + 1) = 64 by omega]; norm_num
  have d : k = k % 18446744073709551616 + 2 ^ t * (2 * 2 ^ (63 - t)) * (k / 18446744073709551616) := by
    rw [← e]; omega
  generalize k % 18446744073709551616 = w at d
  rw [d, mul_assoc, Int.add_mul_ediv_left _ _ (by positivity), mul_assoc, Int.add_mul_emod_self_left]

/-- The bit of a whole number, below zero as well, that a shift of its 64 bits brings to the highest place. -/
theorem t1_moved_bit (k s : ℤ) (l : 0 ≤ s) (u : s ≤ 63) :
    (k % 18446744073709551616 * 2 ^ s.toNat % 18446744073709551616 ≥ 9223372036854775808 ↔ k / 2 ^ (63 - s).toNat % 2 = 1) ∧
      (Rs.bitAnd (Rs.shr (k % 18446744073709551616) (63 - s)) 1 = 1 ↔ k / 2 ^ (63 - s).toNat % 2 = 1) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le l
  have t : (63 - (n : ℤ)).toNat = 63 - n := by omega
  rw [t, ← t1_bit_wrap k (63 - n) (by omega), Int.toNat_natCast]
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (show (18446744073709551616 : ℤ) ≠ 0 by norm_num))
  rw [hw]
  refine ⟨?_, ?_⟩
  · have := t1_moved w n (by omega)
    have e : ((w : ℤ) * 2 ^ n % 18446744073709551616) = ((w * 2 ^ n % 2 ^ 64 : ℕ) : ℤ) := by push_cast; norm_num
    have f : ((w : ℤ) / 2 ^ (63 - n) % 2) = ((w / 2 ^ (63 - n) % 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [e, f, ge_iff_le, show (9223372036854775808 : ℤ) = ((2 ^ 63 : ℕ) : ℤ) by norm_num, Int.ofNat_le, this]
    norm_cast
  · have f : ((w : ℤ) / 2 ^ (63 - n)) = ((w / 2 ^ (63 - n) : ℕ) : ℤ) := by push_cast; rfl
    simp only [Rs.bitAnd, Rs.shr, t, f, Int.toNat_natCast, Int.toNat_one, Nat.and_one_is_mod, Int.ofNat_eq_natCast]
    norm_cast

/-- The fields of a positive normal double: the fraction joined to the exponent field of one, and the exponent as a whole number. -/
theorem t1_split (E m : ℕ) (h1 : 1 ≤ E) (h2 : E ≤ 2046) (h3 : m < 2 ^ 52) :
    Real'.ofBits 52 1023 (Rs.bitOr (Rs.bitAnd ((E : ℤ) * 2 ^ 52 + m) 4503599627370495) 4607182418800017408) = ((m : ℝ) + 2 ^ 52) * 2 ^ (-52 : ℤ) ∧
      Rs.shr ((E : ℤ) * 2 ^ 52 + m) 52 = E ∧
      Real'.ofBits 52 1023 ((E : ℤ) * 2 ^ 52 + m) = ((m : ℝ) + 2 ^ 52) * 2 ^ (-52 : ℤ) * 2 ^ ((E : ℤ) - 1023) := by
  refine ⟨?_, ?_, ?_⟩
  · have a : ((E : ℤ) * 2 ^ 52 + m).toNat &&& 4503599627370495 = m := by
      rw [show (4503599627370495 : ℕ) = 2 ^ 52 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
    have b : m ||| 4607182418800017408 = 2 ^ 52 * 1023 + m := by
      rw [Nat.two_pow_add_eq_or_of_lt h3, Nat.or_comm]
    have c : Rs.bitOr (Rs.bitAnd ((E : ℤ) * 2 ^ 52 + m) 4503599627370495) 4607182418800017408 = ((1023 : ℕ) : ℤ) * 2 ^ 52 + m := by
      simp only [Rs.bitAnd, Rs.bitOr]
      rw [show (4503599627370495 : ℤ).toNat = 4503599627370495 from rfl, show (4607182418800017408 : ℤ).toNat = 4607182418800017408 from rfl, a]
      show ((m ||| 4607182418800017408 : ℕ) : ℤ) = _
      rw [b]
      push_cast; ring
    rw [c, t1_ofBits 1023 m (by norm_num) (by norm_num) h3]
    norm_num
  · show ((E : ℤ) * 2 ^ 52 + m) / 2 ^ (52 : ℤ).toNat = E
    rw [show (52 : ℤ).toNat = 52 from rfl]; omega
  · rw [t1_ofBits E m h1 h2 h3, show (E : ℤ) - 1023 - 52 = -52 + ((E : ℤ) - 1023) by ring, zpow_add₀ (by norm_num), mul_assoc]

theorem t1_exponent_back (E : ℕ) (h1 : 1 ≤ E) (h2 : E ≤ 2046) :
    Real'.ofBits 52 1023 ((4843621399236968448 + ((E : ℤ) - 1023) % 18446744073709551616) % 18446744073709551616) - (6755399441055744.0 : ℝ) =
      (((E : ℤ) - 1023 : ℤ) : ℝ) := by
  rw [show (4843621399236968448 + ((E : ℤ) - 1023) % 18446744073709551616) % 18446744073709551616 = 4843621399236968448 + ((E : ℤ) - 1023) by omega,
    t1_shifted _ (by omega) (by omega), add_sub_cancel_right]

theorem t1_fraction (m : ℕ) (h3 : m < 2 ^ 52) : 1 ≤ ((m : ℝ) + 2 ^ 52) * 2 ^ (-52 : ℤ) ∧ ((m : ℝ) + 2 ^ 52) * 2 ^ (-52 : ℤ) < 2 := by
  have a : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have b : (m : ℝ) < 2 ^ 52 := by exact_mod_cast h3
  have p : (0 : ℝ) < 2 ^ 52 := by positivity
  rw [show (2 : ℝ) ^ (-52 : ℤ) = (2 ^ 52)⁻¹ by rw [zpow_neg]; rfl, ← div_eq_mul_inv]
  exact ⟨by rw [le_div_iff₀ p]; linarith, by rw [div_lt_iff₀ p]; linarith⟩

theorem t1_high_bits (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (2 ^ 63 ≤ a &&& b ↔ 2 ^ 63 ≤ a ∧ 2 ^ 63 ≤ b) ∧ (2 ^ 63 ≤ a ||| b ↔ 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) ∧ a &&& b < 2 ^ 64 ∧ a ||| b < 2 ^ 64 := by
  have k : ∀ n : ℕ, n < 2 ^ 64 → (2 ^ 63 ≤ n ↔ n.testBit 63 = true) := by
    intro n h
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    omega
  have c : a &&& b < 2 ^ 64 := Nat.and_lt_two_pow a hb
  have d : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  refine ⟨?_, ?_, c, d⟩
  · rw [k _ c, k _ ha, k _ hb, Nat.testBit_and, Bool.and_eq_true]
  · rw [k _ d, k _ ha, k _ hb, Nat.testBit_or, Bool.or_eq_true]

theorem t1_flip_bits (a : ℕ) (ha : a < 2 ^ 64) : (2 ^ 63 ≤ a ^^^ 18446744073709551615 ↔ ¬ 2 ^ 63 ≤ a) ∧ a ^^^ 18446744073709551615 < 2 ^ 64 := by
  have k : ∀ n : ℕ, n < 2 ^ 64 → (2 ^ 63 ≤ n ↔ n.testBit 63 = true) := by
    intro n h
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    omega
  have c : a ^^^ 18446744073709551615 < 2 ^ 64 := Nat.xor_lt_two_pow ha (by norm_num)
  refine ⟨?_, c⟩
  rw [k _ c, k _ ha, Nat.testBit_xor, show Nat.testBit 18446744073709551615 63 = true by decide]
  cases a.testBit 63 <;> simp

end

section registers
variable {α : Type} [Num α] {A : Type}

theorem t1_right (a : Array A) (P : A → Gen.outside.Lane α) (n : Int) (l : Gen.outside.Lane α)
    (f : Gen.outside.Lane α → Gen.outside.Lane α → Gen.outside.Lane α) (e : a.size = n.toNat) :
    Gen.outside.Register.with' (α := α) ⟨a.map P⟩ (Gen.outside.Register.filled (α := α) n l) f = ⟨a.map fun x => f (P x) l⟩ := by
  simp only [Gen.outside.Register.with', Gen.outside.Register.filled]
  rw [t1_const_right n.toNat _ _ _ (by simpa using e), Array.map_map]
  rfl

theorem t1_left (a : Array A) (P : A → Gen.outside.Lane α) (n : Int) (l : Gen.outside.Lane α)
    (f : Gen.outside.Lane α → Gen.outside.Lane α → Gen.outside.Lane α) (e : a.size = n.toNat) :
    Gen.outside.Register.with' (α := α) (Gen.outside.Register.filled (α := α) n l) ⟨a.map P⟩ f = ⟨a.map fun x => f l (P x)⟩ := by
  simp only [Gen.outside.Register.with', Gen.outside.Register.filled]
  rw [t1_const_left n.toNat _ _ _ (by simpa using e), Array.map_map]
  rfl

theorem t1_all (a : Array A) (P : A → Gen.outside.Lane α) (f : Gen.outside.Lane α → Gen.outside.Lane α) :
    Gen.outside.Register.each (α := α) ⟨a.map P⟩ f = ⟨a.map fun x => f (P x)⟩ := by
  simp only [Gen.outside.Register.each, Array.map_map, Function.comp_def]
end registers

end ProjModel.T1Bits
