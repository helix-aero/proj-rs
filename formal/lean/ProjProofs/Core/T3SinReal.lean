import ProjProofs.Core.T3AtanReal

namespace ProjModel

open Gen.outside

noncomputable section

theorem t3_empty (p q : Packet ℝ) (hp : p.lanes.size = 0) (hq : q.lanes.size = 0) : p = q := by
  cases p with | mk a =>
  cases q with | mk b =>
  have ha : a = #[] := Array.eq_empty_of_size_eq_zero hp
  have hb : b = #[] := Array.eq_empty_of_size_eq_zero hq
  rw [ha, hb]

theorem t3_cut_atan_real (p : Packet ℝ) (i : Nat) : t3Cut i 1 p.atan = (t3Cut i 1 p).atan := by
  by_cases hi : i < p.lanes.size
  · exact t3_atan_lane_real p i hi
  · apply t3_empty
    · rw [t3_size_cut, t3_size_atan]; omega
    · rw [t3_size_atan, t3_size_cut]; omega

/-- `round_even` over `ℝ` is an integer at most one half away. -/
theorem t3_round_even_real (x : ℝ) : ∃ m : ℤ, (round_even x : ℝ) = m ∧ |x - m| ≤ 1 / 2 := by
  unfold round_even
  dsimp only
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have key : ∃ m : ℤ, (if x - Num.floor x < (0.5 : ℝ) then Num.floor x else if x - Num.floor x > (0.5 : ℝ) then
      Num.floor x + (1.0 : ℝ) else if Int.tmod (Rs.satInt (-2 ^ 63) (2 ^ 63 - 1) (Num.floor x)) 2 = 0 then Num.floor x
      else Num.floor x + (1.0 : ℝ)) = (m : ℝ) ∧ |x - m| ≤ 1 / 2 ∧ (m = ⌊x⌋ ∨ m = ⌊x⌋ + 1) := by
    simp only [num_floor]
    by_cases a : x - ⌊x⌋ < (0.5 : ℝ)
    · refine ⟨⌊x⌋, by rw [ite_eq_left a], ?_, .inl rfl⟩
      have a' : x - ⌊x⌋ < 1 / 2 := lt_of_lt_of_eq a (by norm_num)
      rw [abs_le]; constructor <;> linarith
    · rw [ite_eq_right a]
      have up : (0.5 : ℝ) ≤ x - ⌊x⌋ → |x - ((⌊x⌋ + 1 : ℤ) : ℝ)| ≤ 1 / 2 := by
        intro h
        have h' : 1 / 2 ≤ x - ⌊x⌋ := le_of_eq_of_le (by norm_num) h
        rw [abs_le]; push_cast; constructor <;> linarith
      by_cases b : x - ⌊x⌋ > (0.5 : ℝ)
      · refine ⟨⌊x⌋ + 1, by rw [ite_eq_left b]; push_cast; norm_num, up b.le, .inr rfl⟩
      · rw [ite_eq_right b]
        by_cases c : Int.tmod (Rs.satInt (-2 ^ 63) (2 ^ 63 - 1) ((⌊x⌋ : ℤ) : ℝ)) 2 = 0
        · refine ⟨⌊x⌋, by rw [ite_eq_left c], ?_, .inl rfl⟩
          have b' : x - ⌊x⌋ ≤ 1 / 2 := le_of_le_of_eq (not_lt.mp b) (by norm_num)
          rw [abs_le]; constructor <;> linarith
        · refine ⟨⌊x⌋ + 1, by rw [ite_eq_right c]; push_cast; norm_num, up (not_lt.mp a), .inr rfl⟩
  obtain ⟨m, hm, hb, hr⟩ := key
  refine ⟨m, ?_, hb⟩
  rw [hm, num_copysign]
  split
  · rename_i hx
    have : (m : ℝ) ≤ 0 := by
      have : ⌊x⌋ < 0 := Int.floor_lt.mpr (by exact_mod_cast hx)
      have : m ≤ 0 := by omega
      exact_mod_cast this
    rw [abs_of_nonpos this, neg_neg]
  · rename_i hx
    have : (0 : ℝ) ≤ m := by
      have : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (not_lt.mp hx)
      have : 0 ≤ m := by omega
      exact_mod_cast this
    rw [abs_of_nonneg this]

/-- `sin` of fdlibm on the reduced argument. -/
def t3SinPoly (r : ℝ) : ℝ :=
  r + r ^ 3 * (-1.66666666666666324348e-1 + r ^ 2 * (8.33333333332248946124e-3 + -1.98412698298579493134e-4 * r ^ 2
    + 2.75573137070700676789e-6 * r ^ 4 + -2.50507602534068634195e-8 * r ^ 6 + 1.58969099521155010221e-10 * r ^ 8))

/-- `cos` of fdlibm on the reduced argument. -/
def t3CosPoly (r : ℝ) : ℝ :=
  1 - r ^ 2 / 2 + r ^ 4 * (4.16666666666666019037e-2 + -1.38888888888741095749e-3 * r ^ 2
    + 2.48015872894767294178e-5 * r ^ 4 + -2.75573143513906633035e-7 * r ^ 6 + 2.08757232129817482790e-9 * r ^ 8
    + -1.13596475577881948265e-11 * r ^ 10)

/-- The three parts of `π/2` that the reduction takes away `n` times. -/
def t3HalfPi : ℝ := 1.5707963267948965580 + 6.1232339957367660359e-17 + -1.4973849048591698e-33

/-- The number of quarter turns taken away from `x`. -/
def t3Turns (x : ℝ) : ℝ := round_even (x * 6.3661977236758138243e-1)

/-- The bit `b` of the integer part of `n`, as `integer_bit_mask` reads it. -/
abbrev t3TurnBit (n : ℝ) (b : Int) : Prop :=
  Rs.bitAnd (Rs.shr (wrapped (α := ℝ) (Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) n)) b) 1 = 1

theorem t3_one_bit (n : ℝ) (s : Int) :
    Packet.integer_bit_mask ⟨#[n]⟩ s = ⟨#[decide (t3TurnBit n (63 - s))]⟩ := by
  simp [Packet.integer_bit_mask, t3TurnBit]

/-- `sin_cos` over `ℝ`, for one lane: from `2^20` on, the scalar functions; below, the number of quarter turns `n` is
taken away, the bits 0 and 1 of `n` (and of `n + 1`) choose the polynomial and its sign, and `sin x = x` below `2^-27`. -/
theorem t3_sin_cos_real (x : ℝ) : Packet.sin_cos ⟨#[x]⟩ =
    if |x| < 1048576 then
      let n := t3Turns x
      let r := x - n * t3HalfPi
      let s := if t3TurnBit n 0 then t3CosPoly r else t3SinPoly r
      let c := if t3TurnBit n 0 then t3SinPoly r else t3CosPoly r
      (⟨#[if |x| < 7.450580596923828e-9 then x else if t3TurnBit n 1 then -s else s]⟩,
        ⟨#[if t3TurnBit (n + 1) 1 then -c else c]⟩)
    else (⟨#[Real.sin x]⟩, ⟨#[Real.cos x]⟩) := by
  unfold Packet.sin_cos
  t3_ones [t3_estrin4_real, t3_one_bit, num_fma, num_abs, num_sin, num_cos, Gen.simd.math.S1, Gen.simd.math.S2, Gen.simd.math.S3,
    Gen.simd.math.S4, Gen.simd.math.S5, Gen.simd.math.S6, Gen.simd.math.C1, Gen.simd.math.C2, Gen.simd.math.C3,
    Gen.simd.math.C4, Gen.simd.math.C5, Gen.simd.math.C6, Gen.simd.math.PIO2_HI, Gen.simd.math.PIO2_MID,
    Gen.simd.math.PIO2_LO, Gen.simd.math.TWO_OVER_PI, Gen.simd.math.REDUCTION_LIMIT, num_ofScientific]
  have e1 : (1048576.0 : ℝ) = 1048576 := by norm_num
  have e2 : (1.0 : ℝ) = 1 := by norm_num
  have e0 : (63 : Int) - 63 = 0 := rfl
  have e3 : (63 : Int) - 62 = 1 := rfl
  rw [e1, e2, e0, e3]
  by_cases h : |x| < 1048576
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq]
    have hT : (round_even (x * 6.3661977236758138243e-1) : ℝ) = t3Turns x := rfl
    have hr : -(t3Turns x) * (-1.4973849048591698e-33 : ℝ)
        + (-(t3Turns x) * 6.1232339957367660359e-17
        + (-(t3Turns x) * 1.5707963267948965580 + x)) = x - t3Turns x * t3HalfPi := by
      unfold t3HalfPi; ring
    simp only [hT, hr]
    generalize x - t3Turns x * t3HalfPi = r
    refine Prod.ext ?_ ?_
    · dsimp only
      congr 2
      unfold t3SinPoly t3CosPoly
      split_ifs <;> first | rfl | ring_nf
    · dsimp only
      congr 2
      unfold t3SinPoly t3CosPoly
      split_ifs <;> first | rfl | ring_nf
  · simp only [h, decide_false, Bool.not_false, ite_true, ite_false]

/-- The reduced argument is at most a hair more than `π/4`. -/
theorem t3_reduced_bound (x : ℝ) (h : |x| < 1048576) : |x - t3Turns x * t3HalfPi| ≤ 0.786 := by
  obtain ⟨m, hm, hb⟩ := t3_round_even_real (x * 6.3661977236758138243e-1)
  unfold t3Turns
  rw [hm]
  rw [abs_le] at hb
  rw [abs_lt] at h
  have hc : t3HalfPi * 6.3661977236758138243e-1 - 1 ≤ 1e-15 ∧ -1e-15 ≤ t3HalfPi * 6.3661977236758138243e-1 - 1 := by
    unfold t3HalfPi; constructor <;> norm_num
  have hp : 1.57 ≤ t3HalfPi ∧ t3HalfPi ≤ 1.5708 := by unfold t3HalfPi; constructor <;> norm_num
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨p1, p2⟩ := hp
  have e : x - m * t3HalfPi = (x * 6.3661977236758138243e-1 - m) * t3HalfPi
      - x * (t3HalfPi * 6.3661977236758138243e-1 - 1) := by ring
  have a1 : |(x * 6.3661977236758138243e-1 - m) * t3HalfPi| ≤ 1 / 2 * 1.5708 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, p2⟩) (abs_nonneg _) (by norm_num)
  have a2 : |x * (t3HalfPi * 6.3661977236758138243e-1 - 1)| ≤ 1048576 * 1e-15 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      (by norm_num)
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add a1 a2).trans ?_)
  norm_num

theorem t3_poly_bounds (r : ℝ) (h : |r| ≤ 0.786) : |t3SinPoly r| ≤ 1.1 ∧ |t3CosPoly r| ≤ 1.1 := by
  have hz0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hz1 : r ^ 2 ≤ 0.62 := by
    have := pow_le_pow_left₀ (abs_nonneg r) h 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith
  generalize hz : r ^ 2 = z at hz0 hz1
  have z2 : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 := ⟨by positivity, pow_le_one₀ hz0 (hz1.trans (by norm_num))⟩
  have z3 : 0 ≤ z ^ 3 ∧ z ^ 3 ≤ 1 := ⟨by positivity, pow_le_one₀ hz0 (hz1.trans (by norm_num))⟩
  have z4 : 0 ≤ z ^ 4 ∧ z ^ 4 ≤ 1 := ⟨by positivity, pow_le_one₀ hz0 (hz1.trans (by norm_num))⟩
  have z5 : 0 ≤ z ^ 5 ∧ z ^ 5 ≤ 1 := ⟨by positivity, pow_le_one₀ hz0 (hz1.trans (by norm_num))⟩
  constructor
  · have e : t3SinPoly r = r * (1 + z * (-1.66666666666666324348e-1 + z * (8.33333333332248946124e-3
        + -1.98412698298579493134e-4 * z + 2.75573137070700676789e-6 * z ^ 2 + -2.50507602534068634195e-8 * z ^ 3
        + 1.58969099521155010221e-10 * z ^ 4))) := by rw [← hz]; unfold t3SinPoly; ring
    rw [e, abs_mul]
    generalize hp : (8.33333333332248946124e-3 + -1.98412698298579493134e-4 * z + 2.75573137070700676789e-6 * z ^ 2
      + -2.50507602534068634195e-8 * z ^ 3 + 1.58969099521155010221e-10 * z ^ 4 : ℝ) = p
    have p0 : 0 ≤ p ∧ p ≤ 0.01 := by
      rw [← hp]; constructor <;> norm_num at hz1 ⊢ <;> linarith [z2.1, z2.2, z3.1, z3.2, z4.1, z4.2]
    have q0 : 0 ≤ z * p ∧ z * p ≤ 0.01 := ⟨mul_nonneg hz0 p0.1, by nlinarith [p0.1, p0.2]⟩
    have b1 : |1 + z * (-1.66666666666666324348e-1 + z * p)| ≤ 1 := by
      rw [abs_le]; constructor <;> norm_num at hz1 q0 ⊢ <;> nlinarith [q0.1, q0.2]
    calc |r| * _ ≤ 0.786 * 1 := mul_le_mul h b1 (abs_nonneg _) (by norm_num)
      _ ≤ 1.1 := by norm_num
  · have e : t3CosPoly r = 1 - z / 2 + z ^ 2 * (4.16666666666666019037e-2 + -1.38888888888741095749e-3 * z
        + 2.48015872894767294178e-5 * z ^ 2 + -2.75573143513906633035e-7 * z ^ 3 + 2.08757232129817482790e-9 * z ^ 4
        + -1.13596475577881948265e-11 * z ^ 5) := by rw [← hz]; unfold t3CosPoly; ring
    rw [e]
    generalize hp : (4.16666666666666019037e-2 + -1.38888888888741095749e-3 * z + 2.48015872894767294178e-5 * z ^ 2
      + -2.75573143513906633035e-7 * z ^ 3 + 2.08757232129817482790e-9 * z ^ 4 + -1.13596475577881948265e-11 * z ^ 5 : ℝ) = p
    have p0 : 0 ≤ p ∧ p ≤ 0.05 := by
      rw [← hp]; constructor <;> norm_num at hz1 ⊢ <;> linarith [z2.1, z2.2, z3.1, z3.2, z4.1, z4.2, z5.1, z5.2]
    have q0 : 0 ≤ z ^ 2 * p ∧ z ^ 2 * p ≤ 0.05 := ⟨mul_nonneg z2.1 p0.1, by nlinarith [p0.1, p0.2, z2.1, z2.2]⟩
    rw [abs_le]; constructor <;> norm_num at hz1 q0 ⊢ <;> linarith [q0.1, q0.2]

/-- Over `ℝ` no lane of the sine or of the cosine is above 1.1 in absolute value. -/
theorem t3_sin_cos_bound (x : ℝ) : ∃ s c, Packet.sin_cos ⟨#[x]⟩ = (⟨#[s]⟩, ⟨#[c]⟩) ∧ |s| ≤ 1.1 ∧ |c| ≤ 1.1 := by
  rw [t3_sin_cos_real]
  split
  · rename_i h
    refine ⟨_, _, rfl, ?_, ?_⟩
    · obtain ⟨hs, hc⟩ := t3_poly_bounds _ (t3_reduced_bound x h)
      split_ifs with h1
      · exact h1.le.trans (by norm_num)
      all_goals first | exact hs | exact hc | (rw [abs_neg]; first | exact hs | exact hc)
    · obtain ⟨hs, hc⟩ := t3_poly_bounds _ (t3_reduced_bound x h)
      split_ifs
      all_goals first | exact hs | exact hc | (rw [abs_neg]; first | exact hs | exact hc)
  · exact ⟨_, _, rfl, (Real.abs_sin_le_one x).trans (by norm_num), (Real.abs_cos_le_one x).trans (by norm_num)⟩

end
end ProjModel
