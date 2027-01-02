import ProjProofs.Core.T3SinReal

namespace ProjModel

open Gen.outside

noncomputable section

/-! ## The formulas of one lane over `ℝ` -/

/-- Taylor's polynomial of the exponential, of degree 13. -/
def t3ExpPoly (r : ℝ) : ℝ := ∑ k ∈ Finset.range 14, r ^ k / (k.factorial : ℝ)

theorem t3_exp_reduced_real (r : ℝ) : Gen.simd.math.exp_reduced ⟨#[r]⟩ = ⟨#[t3ExpPoly r]⟩ := by
  unfold Gen.simd.math.exp_reduced Gen.simd.math.EXP_COEFFS
  t3_ones [t3_estrin12_real, num_fma]
  unfold t3ExpPoly
  congr 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, num_ofScientific]
  norm_num
  ring_nf

/-- On whole numbers from -1022 to 1023, the bits that `scale_pow2` builds are those of `2^m`. -/
theorem t3_power_of_two (m : ℤ) (h1 : -1022 ≤ m) (h2 : m ≤ 1023) : power_of_two (m : ℝ) = (2 : ℝ) ^ m := by
  have hs : Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (m : ℝ) = m := by
    have : Num.toInt (m : ℝ) = m := by
      show (if (0 : ℝ) ≤ (m : ℝ) then ⌊(m : ℝ)⌋ else ⌈(m : ℝ)⌉) = m
      split <;> simp
    unfold Rs.satInt
    dsimp only
    rw [this, ite_eq_right (by norm_num; omega), ite_eq_right (by norm_num; omega)]
  obtain ⟨e, he⟩ : ∃ e : ℕ, m + 1023 = e := ⟨(m + 1023).toNat, by omega⟩
  have hw : wrapped (α := ℝ) (Rs.shl (wrapped (α := ℝ) m + 1023) 52) = ((e * 2 ^ 52 : ℕ) : Int) := by
    unfold wrapped Rs.shl TWO_64
    have h52 : (52 : Int).toNat = 52 := rfl
    rw [h52]
    push_cast
    show (m % 18446744073709551616 + 1023) * 2 ^ 52 % 18446744073709551616 = _
    omega
  unfold power_of_two
  rw [hs, hw]
  show Real'.ofBits 52 1023 _ = _
  unfold Real'.ofBits
  have e1 : (((e * 2 ^ 52 : ℕ) : Int)).toNat = e * 2 ^ 52 := Int.toNat_natCast _
  have e2 : e * 2 ^ 52 % 2 ^ 52 = 0 := Nat.mul_mod_left _ _
  have e3 : e * 2 ^ 52 / 2 ^ 52 = e := Nat.mul_div_cancel _ (by norm_num)
  dsimp only
  rw [e1, e2, e3]
  have e4 : e % (2 * 1023 + 2) = e := Nat.mod_eq_of_lt (by omega)
  have e5 : e / (2 * 1023 + 2) % 2 = 0 := by rw [Nat.div_eq_of_lt (by omega)]
  rw [e4, e5, ite_eq_right (by omega : ¬ e = 0), ite_eq_right (by norm_num)]
  rw [Nat.cast_zero, zero_add, one_mul, ← he, ← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]
  congr 1
  push_cast; ring

/-- `ln 2` as `exp` and `log` split it. -/
def t3Ln2 : ℝ := 6.93147180369123816490e-1 + 1.90821492927058770002e-10

theorem t3_one_scale (x k : ℝ) : Packet.scale_pow2 ⟨#[x]⟩ ⟨#[k]⟩ =
    ⟨#[x * power_of_two (round_even (k * (0.5 : ℝ))) * power_of_two (k - round_even (k * (0.5 : ℝ)))]⟩ := by
  simp [Packet.scale_pow2, Packet.with']

/-- `scale_pow2` multiplies by `2^n` exactly, for a whole `n` up to 2000 in absolute value. -/
theorem t3_scale_real (x : ℝ) (n : ℤ) (h1 : -2000 ≤ n) (h2 : n ≤ 2000) :
    Packet.scale_pow2 ⟨#[x]⟩ ⟨#[(n : ℝ)]⟩ = ⟨#[x * 2 ^ n]⟩ := by
  obtain ⟨m, hm, hb2⟩ := t3_round_even_real ((n : ℝ) * (0.5 : ℝ))
  have h1' : (-2000 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2000 := by exact_mod_cast h2
  have e05 : (0.5 : ℝ) = 1 / 2 := by norm_num
  rw [abs_le, e05] at hb2
  have a3 : (m : ℝ) ≤ 1001 := by linarith [hb2.1]
  have a4 : (-1001 : ℝ) ≤ m := by linarith [hb2.2]
  have a5 : ((n - m : ℤ) : ℝ) ≤ 1001 := by push_cast; linarith [hb2.2]
  have a6 : (-1001 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by push_cast; linarith [hb2.1]
  have b3 : m ≤ 1001 := by exact_mod_cast a3
  have b4 : -1001 ≤ m := by exact_mod_cast a4
  have b5 : n - m ≤ 1001 := by exact_mod_cast a5
  have b6 : -1001 ≤ n - m := by exact_mod_cast a6
  rw [t3_one_scale, hm, ← Int.cast_sub, t3_power_of_two m (by omega) (by omega), t3_power_of_two _ (by omega) (by omega),
    mul_assoc, ← zpow_add₀ (by norm_num), show m + (n - m) = n by ring]

theorem t3_turns_bound (z : ℝ) (n : ℤ) (h : |z| ≤ 700) (hb : |z * 1.44269504088896338700 - n| ≤ 1 / 2) :
    -2000 ≤ n ∧ n ≤ 2000 := by
  rw [abs_le] at h hb
  have c : (1.44269504088896338700 : ℝ) ≤ 1.5 ∧ (0 : ℝ) ≤ 1.44269504088896338700 := by constructor <;> norm_num
  have a1 : (n : ℝ) ≤ 2000 := by nlinarith [hb.1, h.2, c.1, c.2]
  have a2 : (-2000 : ℝ) ≤ n := by nlinarith [hb.2, h.1, c.1, c.2]
  exact ⟨by exact_mod_cast a2, by exact_mod_cast a1⟩

/-- `exp` over `ℝ`, for one lane: up to 700 in absolute value, `x` less `n` times `ln 2` goes through Taylor's polynomial
of degree 13 and the result is multiplied by `2^n` exactly; beyond, the scalar exponential. -/
theorem t3_exp_real (x : ℝ) : ∃ n : ℤ, (round_even (x * 1.44269504088896338700) : ℝ) = n ∧
    Packet.exp ⟨#[x]⟩ = ⟨#[if |x| ≤ 700 then t3ExpPoly (x - n * t3Ln2) * 2 ^ n else Real.exp x]⟩ := by
  obtain ⟨n, hn, hb⟩ := t3_round_even_real (x * 1.44269504088896338700)
  refine ⟨n, hn, ?_⟩
  unfold Packet.exp
  t3_ones [num_fma, num_abs, num_exp, t3_exp_reduced_real, Gen.simd.math.INV_LN2, Gen.simd.math.LN2_HI, Gen.simd.math.LN2_LO,
    num_ofScientific]
  have e1 : (700.0 : ℝ) = 700 := by norm_num
  rw [e1]
  by_cases h : |x| ≤ 700
  · simp only [h, decide_true, Bool.not_true, ite_true, hn]
    obtain ⟨b1, b2⟩ := t3_turns_bound x n h hb
    rw [t3_scale_real _ n b1 b2, t3_one_patch, ite_eq_right (by decide)]
    unfold t3Ln2
    congr 4
    ring_nf
  · simp only [h, decide_false, Bool.not_false, Bool.false_eq_true, ite_false]
    rw [t3_one_scale, t3_one_patch, ite_eq_left rfl]

theorem t3_one_loop (z : ℝ) (l : Array ℝ) (s : ℝ) :
    (forIn (m := Id) l (⟨#[s]⟩ : Packet ℝ) fun c q => ForInStep.yield (Packet.mul_add ⟨#[z]⟩ q ⟨#[c]⟩))
      = ⟨#[l.toList.foldl (fun q c => z * q + c) s]⟩ := by
  have := t3_one_horner (α := ℝ) z z l s
  simpa only [t3_one_splat_like, num_fma] using this

/-- `sinh` for large arguments over `ℝ`, for one lane: half of what `exp` gives less its inverse. -/
theorem t3_sinh_exponential_real (x : ℝ) : ∃ v, Packet.exp ⟨#[x]⟩ = ⟨#[v]⟩ ∧
    Gen.simd.math.sinh_exponential ⟨#[x]⟩ = ⟨#[(v - 1 / v) / 2]⟩ := by
  obtain ⟨n, -, h⟩ := t3_exp_real x
  refine ⟨_, h, ?_⟩
  unfold Gen.simd.math.sinh_exponential
  dsimp only
  rw [h]
  t3_ones [num_ofScientific]
  congr 2
  norm_num
  ring_nf

/-- The series of `sinh` over `ℝ`, for one lane: Taylor's polynomial of degree 17. -/
theorem t3_sinh_series_real (x : ℝ) :
    Gen.simd.math.sinh_series ⟨#[x]⟩ = ⟨#[∑ k ∈ Finset.range 9, x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)]⟩ := by
  unfold Gen.simd.math.sinh_series
  simp only [Id.run, bind, pure]
  t3_ones [num_fma, t3_one_loop]
  have e : (Rs.slice (Gen.fmath.SINH_COEFFS (α := ℝ)) 0 7).reverse.toList = [(1.0 : ℝ) / 1307674368000.0,
      (1.0 : ℝ) / 6227020800.0, (1.0 : ℝ) / 39916800.0, (1.0 : ℝ) / 362880.0, (1.0 : ℝ) / 5040.0, (1.0 : ℝ) / 120.0,
      (1.0 : ℝ) / 6.0] := by
    simp [Rs.slice, Gen.fmath.SINH_COEFFS]
  have e2 : Rs.idx (Gen.fmath.SINH_COEFFS (α := ℝ)) 7 = (1.0 : ℝ) / 355687428096000.0 := rfl
  rw [e, e2]
  congr 2
  simp only [List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
  ring_nf

/-- `centered_mantissa` over `ℝ`, for one lane: the two parts `(m, e)` that `split_exponent` reads in the bits, or
`(m/2, e + 1)` when `m` is above `√2`; `m·2^e` is the same number. -/
theorem t3_centered_real (x : ℝ) : ∃ m e : ℝ, Packet.split_exponent ⟨#[x]⟩ = (⟨#[m]⟩, ⟨#[e]⟩) ∧
    Gen.simd.math.centered_mantissa ⟨#[x]⟩ =
      (⟨#[if m > 1.4142135623730951 then m / 2 else m]⟩, ⟨#[if m > 1.4142135623730951 then e + 1 else e]⟩) := by
  obtain ⟨m, e, h⟩ : ∃ m e : ℝ, Packet.split_exponent ⟨#[x]⟩ = (⟨#[m]⟩, ⟨#[e]⟩) :=
    ⟨_, _, by unfold Packet.split_exponent Packet.each; simp only [List.map_toArray, List.map_cons, List.map_nil]; rfl⟩
  refine ⟨m, e, h, ?_⟩
  unfold Gen.simd.math.centered_mantissa
  dsimp only
  rw [h]
  t3_ones [Gen.simd.math.SQRT_2, num_ofScientific, decide_eq_true_eq]
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  have e2 : m * (0.5 : ℝ) = m / 2 := by norm_num; ring
  rw [e1, e2]

/-- `ln(1+f)` of Cephes, as `log` computes it: `f − f²/2 + f³ P(f)/Q(f)`. -/
def t3LogPoly (f : ℝ) : ℝ :=
  f - f ^ 2 / 2 + f ^ 3 * (7.70838733755885391666 + 1.79368678507819816313e1 * f + 1.44989225341610930846e1 * f ^ 2
    + 4.70579119878881725854 * f ^ 3 + 4.97494994976747001425e-1 * f ^ 4 + 1.01875663804580931796e-4 * f ^ 5)
  / (2.31251620126765340583e1 + 7.11544750618563894466e1 * f + 8.29875266912776603211e1 * f ^ 2
    + 4.52279145837532221105e1 * f ^ 3 + 1.12873587189167450590e1 * f ^ 4 + f ^ 5)

/-- `log` over `ℝ`, for one lane: on a positive normal number, `e·ln 2 + L(m − 1)` for the mantissa and the exponent of
`centered_mantissa`; elsewhere the scalar logarithm. -/
theorem t3_log_real (x : ℝ) :
    ((2.2250738585072014e-308 : ℝ) ≤ x ∧ x ≤ 1.7976931348623157e308 → ∃ m e : ℝ,
      Gen.simd.math.centered_mantissa ⟨#[x]⟩ = (⟨#[m]⟩, ⟨#[e]⟩) ∧ Packet.log ⟨#[x]⟩ = ⟨#[e * t3Ln2 + t3LogPoly (m - 1)]⟩) ∧
    (¬ ((2.2250738585072014e-308 : ℝ) ≤ x ∧ x ≤ 1.7976931348623157e308) → Packet.log ⟨#[x]⟩ = ⟨#[Real.log x]⟩) := by
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  constructor
  · intro h
    obtain ⟨m0, e0, -, hc⟩ := t3_centered_real x
    refine ⟨_, _, hc, ?_⟩
    have hp : Gen.simd.math.positive_normal ⟨#[x]⟩ = ⟨#[true]⟩ := by rw [t3_positive_normal_real, decide_eq_true h]
    unfold Packet.log
    t3_ones [hp, ite_true, hc]
    generalize (if m0 > 1.4142135623730951 then m0 / 2 else m0) = m
    generalize (if m0 > 1.4142135623730951 then e0 + 1 else e0) = e
    t3_ones [Gen.simd.math.LOG_P, Gen.simd.math.LOG_Q, t3_estrin5_real, t3_estrin5_monic_real, num_fma, Gen.simd.math.LN2_HI,
      Gen.simd.math.LN2_LO, num_ofScientific, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, e1]
    unfold t3Ln2 t3LogPoly
    congr 2
    generalize m - 1 = f
    ring
  · intro h
    obtain ⟨m0, e0, -, hc⟩ := t3_centered_real 1
    unfold Packet.log
    t3_ones [t3_positive_normal_real, h, decide_false, Bool.false_eq_true, ite_false, num_ofScientific, e1, hc,
      Gen.simd.math.LOG_P, Gen.simd.math.LOG_Q, t3_estrin5_real, t3_estrin5_monic_real, Bool.not_false, ite_true, num_ln]

/-- `tan` over `ℝ`, for one lane: the quotient of the two results of `sin_cos`; from `2^20` on it is the tangent. -/
theorem t3_tan_real (x : ℝ) : (∃ s c, Packet.sin_cos ⟨#[x]⟩ = (⟨#[s]⟩, ⟨#[c]⟩) ∧ Packet.tan ⟨#[x]⟩ = ⟨#[s / c]⟩) ∧
    (1048576 ≤ |x| → Packet.tan ⟨#[x]⟩ = ⟨#[Real.tan x]⟩) := by
  constructor
  · obtain ⟨s, c, h, -, -⟩ := t3_sin_cos_bound x
    refine ⟨s, c, h, ?_⟩
    unfold Packet.tan; rw [h]; exact t3_one_div s c
  · intro hx
    unfold Packet.tan
    rw [t3_sin_cos_real, ite_eq_right (not_lt.mpr hx)]
    dsimp only
    rw [t3_one_div, Real.tan_eq_sin_div_cos]

theorem t3_one_patch_true (x : ℝ) (r : Packet ℝ) (h : r.lanes.size = 1) (f : ℝ → ℝ) :
    Gen.simd.math.patch ⟨#[x]⟩ r ⟨#[true]⟩ f = ⟨#[f x]⟩ := by
  obtain ⟨l⟩ := r
  obtain ⟨y, rfl⟩ := Array.size_eq_one_iff.mp h
  rw [t3_one_patch, ite_eq_left rfl]

/-- `asinh` over `ℝ`, for one lane alone: below 0.15 the odd polynomial of degree 23 of the series, from `1e150` on the
scalar function. -/
theorem t3_asinh_real (x : ℝ) :
    (|x| < 0.15 → Packet.asinh ⟨#[x]⟩ = ⟨#[x + x ^ 3 * ((Rs.slice (Gen.fmath.ASINH_SERIES (α := ℝ)) 0 10).reverse.toList.foldl
      (fun q c => x ^ 2 * q + c) (-0.0073125258735988454))]⟩) ∧
    ((1e150 : ℝ) ≤ |x| → Packet.asinh ⟨#[x]⟩ = ⟨#[Real.arsinh x]⟩) := by
  have hb := t3_below_one Gen.simd.math.SERIES_LIMIT x
  unfold t3AllBelow at hb
  unfold Packet.asinh
  simp only [Id.run, bind, pure]
  rw [hb]
  constructor
  · intro h
    have h' : |x| < Gen.simd.math.SERIES_LIMIT := h
    rw [ite_eq_left (decide_eq_true h')]
    t3_ones [num_fma, t3_one_loop]
    have e2 : Rs.idx (Gen.fmath.ASINH_SERIES (α := ℝ)) 10 = (-0.0073125258735988454 : ℝ) := rfl
    rw [e2, show x * x = x ^ 2 by ring]
    congr 2; ring_nf
  · intro h
    have h' : ¬ |x| < Gen.simd.math.SERIES_LIMIT :=
      not_lt.mpr (le_trans (by unfold Gen.simd.math.SERIES_LIMIT; norm_num) h)
    have h2 : ¬ |x| < (1.0e150 : ℝ) := not_lt.mpr (le_of_eq_of_le (by norm_num) h)
    rw [ite_eq_right (by simp [h'])]
    have hm : PacketMask.not (α := ℝ) ((Packet.abs (⟨#[x]⟩ : Packet ℝ)).lt (Packet.splat_like ⟨#[x]⟩ 1.0e150)) = ⟨#[true]⟩ := by
      t3_ones [num_abs]
      rw [decide_eq_false h2]; rfl
    rw [hm]
    refine t3_one_patch_true x _ ?_ _
    t3_sizes [t3_size_log1p_from, t3_size_log, t3_size_add_one]
    rfl

/-- `atanh` over `ℝ`, for one lane alone: below 0.15 the odd polynomial of degree 25 of the series. -/
theorem t3_atanh_real (x : ℝ) (h : |x| < 0.15) : Packet.atanh ⟨#[x]⟩ =
    ⟨#[x + x ^ 3 * ((Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 11).reverse.toList.foldl
      (fun q c => x ^ 2 * q + c) (1 / 25))]⟩ := by
  have hb := t3_below_one Gen.simd.math.SERIES_LIMIT x
  unfold t3AllBelow at hb
  unfold Packet.atanh
  simp only [Id.run, bind, pure]
  rw [hb]
  have h' : |x| < Gen.simd.math.SERIES_LIMIT := h
  rw [ite_eq_left (decide_eq_true h')]
  t3_ones [num_fma, t3_one_loop]
  have e2 : Rs.idx (Gen.fmath.ATANH_TAIL (α := ℝ)) 11 = (1 / 25 : ℝ) := by
    show (1.0 : ℝ) / 25.0 = 1 / 25
    norm_num
  rw [e2, show x * x = x ^ 2 by ring]
  congr 2; ring_nf

end
end ProjModel
