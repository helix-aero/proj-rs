import ProjProofs.Projections.Z6GeodInverseH

/-! # `geodesic`: the inverse problem along a meridian -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

/-- The six coefficients of the second series of the program. -/
def c2L : ℕ → List Mono
  | 1 => [(1 / 2, 1, 0, 0), (1 / 16, 3, 0, 0), (1 / 32, 5, 0, 0)]
  | 2 => [(3 / 16, 2, 0, 0), (1 / 32, 4, 0, 0), (35 / 2048, 6, 0, 0)]
  | 3 => [(5 / 48, 3, 0, 0), (5 / 256, 5, 0, 0)]
  | 4 => [(35 / 512, 4, 0, 0), (7 / 512, 6, 0, 0)]
  | 5 => [(63 / 1280, 5, 0, 0)]
  | 6 => [(77 / 2048, 6, 0, 0)]
  | _ => []

noncomputable def C2 (e : ℝ) (l : ℕ) : ℝ := ev e 0 0 (c2L l)

theorem z6_c2f_seven (e : ℝ) {c : Array ℝ} (h : c.size = 7) :
    ∃ c0, c2f e c = #[c0, C2 e 1, C2 e 2, C2 e 3, C2 e 4, C2 e 5, C2 e 6] := by
  obtain ⟨c0, d1, d2, d3, d4, d5, d6, rfl⟩ := z6_seven h
  refine ⟨c0, ?_⟩
  simp only [c2f, id_run, id_pure, x3_r_fourier_eq]
  simp only [C2, c2L, ev]; norm_num; repeat' apply And.intro
  all_goals ring1

theorem z6_a2m1f (e : ℝ) : a2m1f e = ((-11 * e ^ 6 - 28 * e ^ 4 - 192 * e ^ 2) / 256 - e) / (1 + e) := by
  have m : Int.tdiv (N_SERIES (α := ℝ)) 2 = 3 := by decide
  have rg : (-(2 ^ 31) : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  have i4 (a b c d f : ℝ) : Rs.idx #[a, b, c, d, f] 4 = f := rfl
  simp only [a2m1f, m, rg, and_self, ite_true, Except.toOption, Option.getD_some, x3_r_polyvalx3, x3_r_geod_sq', idx0, idx1, idx2, idx3,
    show (3 : ℤ) + 1 = 4 from rfl, i4, num_add, num_sub, num_div, num_mul, num_neg, one_lit, zero_lit]
  norm_num
  ring

/-- A sine series with small coefficients changes little. -/
theorem z6_series_slow {C : ℕ → ℝ} {K : ℝ} (h : ∑ l ∈ Finset.range 6, |C (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ K) (t u : ℝ) :
    |series C u - series C t| ≤ K * |u - t| := by
  have b (x : ℝ) : ‖∑ l ∈ Finset.range 6, C (l + 1) * (cos (((l + 1 : ℕ) : ℝ) * (2 * x)) * (((l + 1 : ℕ) : ℝ) * 2))‖ ≤ K := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun l hl => ?_) h)
    have p : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg p]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc _ ≤ 1 * (((l + 1 : ℕ) : ℝ) * 2) := mul_le_mul_of_nonneg_right (abs_cos_le_one _) p
      _ = _ := one_mul _
  have key := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (x3_s_series_slope C u).hasDerivWithinAt) (fun u _ => b u) (Set.mem_univ t) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs] using key

theorem z6_coefs {e : ℝ} (he : |e| ≤ 1 / 100) : (∑ l ∈ Finset.range 6, |C1 e (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ 12 / 1000) ∧
    ∑ l ∈ Finset.range 6, |C2 e (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ 12 / 1000 := by
  have z : |(0 : ℝ)| ≤ 1 / 100 := by norm_num
  have p (A : List Mono) (m : ℕ) (K : ℚ) (h : small m K A = true) : |ev e 0 0 A| ≤ K * (1 / 100) ^ m := x3_p_small he z le_rfl (by simp) m K A h
  constructor
  · have a1 := p (c1 1) 1 (51 / 100) (by decide +kernel)
    have a2 := p (c1 2) 2 (19 / 100) (by decide +kernel)
    have a3 := p (c1 3) 2 (19 / 100) (by decide +kernel)
    have a4 := p (c1 4) 2 (19 / 100) (by decide +kernel)
    have a5 := p (c1 5) 2 (19 / 100) (by decide +kernel)
    have a6 := p (c1 6) 2 (19 / 100) (by decide +kernel)
    unfold C1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at a1 a2 a3 a4 a5 a6 ⊢
    linarith
  · have a1 := p (c2L 1) 1 (51 / 100) (by decide +kernel)
    have a2 := p (c2L 2) 2 (19 / 100) (by decide +kernel)
    have a3 := p (c2L 3) 2 (19 / 100) (by decide +kernel)
    have a4 := p (c2L 4) 2 (19 / 100) (by decide +kernel)
    have a5 := p (c2L 5) 2 (19 / 100) (by decide +kernel)
    have a6 := p (c2L 6) 2 (19 / 100) (by decide +kernel)
    unfold C2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at a1 a2 a3 a4 a5 a6 ⊢
    linarith

/-- Over nearly half a turn, a sine series comes back near its first value. -/
theorem z6_series_turn_near {C : ℕ → ℝ} {K : ℝ} (h : ∑ l ∈ Finset.range 6, |C (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ K) (t u : ℝ) :
    |series C u - series C t| ≤ K * |sin (u - t)| := by
  have mul (l : ℕ) (x : ℝ) : |sin ((l : ℝ) * x)| ≤ l * |sin x| := by
    induction l with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, sin_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 := mul_le_mul ih (abs_cos_le_one x) (abs_nonneg _) (by positivity)
      have a2 := mul_le_mul_of_nonneg_right (abs_cos_le_one ((n : ℝ) * x)) (abs_nonneg (sin x))
      linarith
  unfold series
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_)
    ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))))
  rw [← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [sin_sub_sin, show (((l + 1 : ℕ) : ℝ) * (2 * u) - ((l + 1 : ℕ) : ℝ) * (2 * t)) / 2 = ((l + 1 : ℕ) : ℝ) * (u - t) by
      ring, abs_mul, abs_mul, abs_two]
  have a1 := mul (l + 1) (u - t)
  have a2 := mul_le_mul a1 (abs_cos_le_one ((((l + 1 : ℕ) : ℝ) * (2 * u) + ((l + 1 : ℕ) : ℝ) * (2 * t)) / 2)) (abs_nonneg _) (by positivity)
  linarith

/-- The sizes of the coefficients, by the size of the third flattening. -/
theorem z6_coefs_by {e : ℝ} (he : |e| ≤ 1 / 100) : (∑ l ∈ Finset.range 6, |C1 e (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ 12 / 10 * |e|) ∧
    ∑ l ∈ Finset.range 6, |C2 e (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ 12 / 10 * |e| := by
  have z : |(0 : ℝ)| ≤ |e| := by rw [abs_zero]; exact abs_nonneg e
  have p (A : List Mono) (m : ℕ) (K : ℚ) (h : small m K A = true) : |ev e 0 0 A| ≤ K * |e| ^ m := x3_p_small le_rfl z he (by simp) m K A h
  have e2 : |e| ^ 2 ≤ 1 / 100 * |e| := by rw [pow_two]; exact mul_le_mul_of_nonneg_right he (abs_nonneg e)
  rw [sq_abs] at e2
  have e0 := abs_nonneg e
  constructor
  · have a1 := p (c1 1) 1 (51 / 100) (by decide +kernel)
    have a2 := p (c1 2) 2 (19 / 100) (by decide +kernel)
    have a3 := p (c1 3) 2 (19 / 100) (by decide +kernel)
    have a4 := p (c1 4) 2 (19 / 100) (by decide +kernel)
    have a5 := p (c1 5) 2 (19 / 100) (by decide +kernel)
    have a6 := p (c1 6) 2 (19 / 100) (by decide +kernel)
    unfold C1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at a1 a2 a3 a4 a5 a6 ⊢
    linarith
  · have a1 := p (c2L 1) 1 (51 / 100) (by decide +kernel)
    have a2 := p (c2L 2) 2 (19 / 100) (by decide +kernel)
    have a3 := p (c2L 3) 2 (19 / 100) (by decide +kernel)
    have a4 := p (c2L 4) 2 (19 / 100) (by decide +kernel)
    have a5 := p (c2L 5) 2 (19 / 100) (by decide +kernel)
    have a6 := p (c2L 6) 2 (19 / 100) (by decide +kernel)
    unfold C2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at a1 a2 a3 a4 a5 a6 ⊢
    linarith

/-- What `lengths` adds to the reduced length is small, and not negative on an oblate ellipsoid over nearly half a turn. -/
theorem z6_lengths_reduced (g : Geodesic ℝ) {e : ℝ} (he : |e| ≤ 1 / 100) (t1 t2 d1 d2 : ℝ) (le : t1 ≤ t2) (cb : ℝ × ℝ) {c : Array ℝ}
    (hc : c.size = 7) :
    ∃ J, |J| ≤ 45 / 1000 * (t2 - t1) ∧ (0 ≤ e → 2 ≤ t2 - t1 → |sin (t2 - t1)| ≤ 1 / 4 → 0 ≤ J) ∧
        (g.lengths e (t2 - t1) ⟨sin t1, cos t1, d1⟩ ⟨sin t2, cos t2, d2⟩ cb 3 c).1.m12b =
      d2 * (cos t1 * sin t2) - d1 * (sin t1 * cos t2) - cos t1 * cos t2 * J := by
  obtain ⟨-, c0, hC⟩ := z6_c1f_seven e hc
  obtain ⟨c0', hC'⟩ := z6_c2f_seven e (c := Array.replicate (Int.toNat (NC (α := ℝ))) (0.0 : ℝ)) rfl
  have w1 : Rs.bitAnd 3 (Rs.bitOr (Rs.bitOr (Rs.bitOr (WANT_M12B (α := ℝ)) (WANT_M0 (α := ℝ))) (WANT_M12 (α := ℝ)))
      (WANT_M21 (α := ℝ))) ≠ 0 := by show Rs.bitAnd 3 (Rs.bitOr (Rs.bitOr (Rs.bitOr 2 4) 8) 16) ≠ 0; decide
  have w2 : Rs.bitAnd 3 (WANT_S12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 3 1 ≠ 0; decide
  have w3 : Rs.bitAnd 3 (WANT_M12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 3 2 ≠ 0; decide
  have w4 : ¬ Rs.bitAnd 3 (Rs.bitOr (WANT_M12 (α := ℝ)) (WANT_M21 (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 3 (Rs.bitOr 8 16) ≠ 0; decide
  obtain ⟨e0, e1⟩ := abs_le.mp he
  refine ⟨(a1m1f e - a2m1f e) * (t2 - t1) + ((1 + a1m1f e) * (series (C1 e) t2 - series (C1 e) t1) - (1 + a2m1f e) *
      (series (C2 e) t2 - series (C2 e) t1)), ?_, fun pos two near => ?_, ?_⟩
  · have e2 : e ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; gcongr
    have e4 : e ^ 4 ≤ (1 / 100) ^ 4 := by rw [← Even.pow_abs (by decide)]; gcongr
    have e6 : e ^ 6 ≤ (1 / 100) ^ 6 := by rw [← Even.pow_abs (by decide)]; gcongr
    have p2 : 0 ≤ e ^ 2 := by positivity
    have p4 : 0 ≤ e ^ 4 := by positivity
    have p6 : 0 ≤ e ^ 6 := by positivity
    have a1 : |a1m1f e| ≤ 102 / 10000 := by
      rw [x3_r_a1m1f_eq, abs_div, abs_of_pos (show 0 < 1 - e by linarith), div_le_iff₀ (by linarith), abs_le]
      constructor <;> linarith
    have a2 : |a2m1f e| ≤ 102 / 10000 := by
      rw [z6_a2m1f, abs_div, abs_of_pos (show 0 < 1 + e by linarith), div_le_iff₀ (by linarith), abs_le]
      constructor <;> linarith
    have b1 := z6_series_slow (z6_coefs he).1 t1 t2
    have b2 := z6_series_slow (z6_coefs he).2 t1 t2
    rw [abs_of_nonneg (show 0 ≤ t2 - t1 by linarith)] at b1 b2
    have t0 : 0 ≤ t2 - t1 := by linarith
    have a1' := abs_le.mp a1
    have a2' := abs_le.mp a2
    have x1 : |(a1m1f e - a2m1f e) * (t2 - t1)| ≤ 204 / 10000 * (t2 - t1) := by
      rw [abs_mul, abs_of_nonneg t0]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) t0
    have x2 : |(1 + a1m1f e) * (series (C1 e) t2 - series (C1 e) t1)| ≤ 102 / 100 * (12 / 1000 * (t2 - t1)) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) b1 (abs_nonneg _) (by norm_num)
    have x3 : |(1 + a2m1f e) * (series (C2 e) t2 - series (C2 e) t1)| ≤ 102 / 100 * (12 / 1000 * (t2 - t1)) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) b2 (abs_nonneg _) (by norm_num)
    refine ((abs_add_le _ _).trans (add_le_add x1 ((abs_sub _ _).trans (add_le_add x2 x3)))).trans ?_
    linarith
  · have ea : |e| = e := abs_of_nonneg pos
    have b1 := (z6_series_turn_near (z6_coefs_by he).1 t1 t2).trans (mul_le_mul_of_nonneg_left near (by positivity))
    have b2 := (z6_series_turn_near (z6_coefs_by he).2 t1 t2).trans (mul_le_mul_of_nonneg_left near (by positivity))
    rw [ea] at b1 b2
    have e2 : e ^ 2 ≤ 1 / 100 * e := by rw [pow_two]; exact mul_le_mul_of_nonneg_right e1 pos
    have e4 : 0 ≤ e ^ 4 := by positivity
    have e4' : e ^ 4 ≤ 1 := pow_le_one₀ pos (by linarith)
    have e6 : 0 ≤ e ^ 6 := by positivity
    have e6' : e ^ 6 ≤ 1 := pow_le_one₀ pos (by linarith)
    have e22 : 0 ≤ e ^ 2 := by positivity
    have a1 : e ≤ a1m1f e ∧ a1m1f e ≤ 2 / 100 := by
      rw [x3_r_a1m1f_eq, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      have : e ^ 6 ≤ e ^ 2 * 1 := by
        rw [show e ^ 6 = e ^ 2 * e ^ 4 by ring]; exact mul_le_mul_of_nonneg_left e4' e22
      have : e ^ 4 ≤ e ^ 2 * 1 := by
        rw [show e ^ 4 = e ^ 2 * e ^ 2 by ring]; exact mul_le_mul_of_nonneg_left (by linarith) e22
      constructor <;> linarith
    have a2 : a2m1f e ≤ -(9 / 10 * e) ∧ -(2 / 100) ≤ a2m1f e := by
      rw [z6_a2m1f, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
      have : e ^ 6 ≤ e ^ 2 * 1 := by
        rw [show e ^ 6 = e ^ 2 * e ^ 4 by ring]; exact mul_le_mul_of_nonneg_left e4' e22
      have : e ^ 4 ≤ e ^ 2 * 1 := by
        rw [show e ^ 4 = e ^ 2 * e ^ 2 by ring]; exact mul_le_mul_of_nonneg_left (by linarith) e22
      constructor <;> linarith
    have x1 : 38 / 10 * e ≤ (a1m1f e - a2m1f e) * (t2 - t1) := by
      calc _ = 19 / 10 * e * 2 := by ring
        _ ≤ _ := mul_le_mul (by linarith [a1.1, a2.1]) two (by norm_num) (by linarith [a1.1, a2.1])
    have x2 : |(1 + a1m1f e) * (series (C1 e) t2 - series (C1 e) t1)| ≤ 102 / 100 * (12 / 10 * e * (1 / 4)) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith [a1.1], by linarith [a1.2]⟩) b1 (abs_nonneg _) (by norm_num)
    have x3 : |(1 + a2m1f e) * (series (C2 e) t2 - series (C2 e) t1)| ≤ 102 / 100 * (12 / 10 * e * (1 / 4)) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith [a2.2], by linarith [a2.1]⟩) b2 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp x2).1, (abs_le.mp x3).2]
  · unfold Geodesic.lengths
    simp only [id_run, id_pure, id_bind, w1, w2, w3, w4, decide_true, decide_false, or_true, Bool.false_eq_true,
      ↓reduceIte, hC, hC', x3_r_series, one_lit, num_add, num_mul, num_sub, ne_eq, not_false_eq_true]

/-- On a meridian, toward a place that is less than half a turn away, the reduced length is not negative. -/
theorem z6_reduced_positive {f ep s1 c1 s2 c2 κ σ J : ℝ} (hf : |f| ≤ 1 / 100) (eps : |ep| ≤ 206 / 100 * |f|) (s10 : s1 ≤ 0) (c10 : 0 < c1)
    (c20 : 0 < c2)
    (u1 : c1 ^ 2 + s1 ^ 2 = 1) (u2 : c2 ^ 2 + s2 ^ 2 = 1) (le : |s2| ≤ -s1) (hκ : κ = 1 ∨ κ = -1) (σ0 : 0 ≤ σ) (σ1 : σ ≤ π)
    (hs : sin σ = κ * c1 * s2 - s1 * c2) (hc : cos σ = κ * c1 * c2 + s1 * s2) (hJ : |J| ≤ 45 / 1000 * σ)
    (far : κ = -1 → 0 ≤ J ∨ σ ≤ 29 / 10 ∨ 1 / 5 * (c1 * c2) ≤ sin σ) :
    0 ≤ √(1 + ep * (s2 * s2)) * (κ * c1 * s2) - √(1 + ep * (s1 * s1)) * (s1 * c2) - κ * c1 * c2 * J := by
  have eps0 := abs_le.mp (eps.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
  have X0 : 0 ≤ sin σ := sin_nonneg_of_nonneg_of_le_pi σ0 σ1
  have s1q : s1 * s1 ≤ 1 := by linarith [sq_nonneg c1]
  have s2q : s2 * s2 ≤ 1 := by linarith [sq_nonneg c2]
  have root (x : ℝ) (h0 : 0 ≤ x * x) (h1 : x * x ≤ 1) : 0 ≤ 1 + ep * (x * x) ∧ 98 / 100 ≤ √(1 + ep * (x * x)) := by
    have := mul_nonneg h0 (show 0 ≤ ep + 3 / 100 by linarith [eps0.1])
    exact ⟨by linarith, le_sqrt_of_sq_le (by linarith)⟩
  obtain ⟨r1, b1⟩ := root s1 (mul_self_nonneg _) s1q
  obtain ⟨r2, b2⟩ := root s2 (mul_self_nonneg _) s2q
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = √(1 + ep * (s1 * s1)) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = √(1 + ep * (s2 * s2)) := ⟨_, rfl⟩
  have q1 : D1 ^ 2 = 1 + ep * (s1 * s1) := by rw [hD1]; exact sq_sqrt r1
  have q2 : D2 ^ 2 = 1 + ep * (s2 * s2) := by rw [hD2]; exact sq_sqrt r2
  rw [← hD1] at b1 ⊢
  rw [← hD2] at b2 ⊢
  have κκ : κ ^ 2 = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  have κa : |κ| = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  have sb1 : |s1| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg c1]) one_pos.le
  have cb1 : |c1| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg s1]) one_pos.le
  have sb2 : |s2| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg c2]) one_pos.le
  have cb2 : |c2| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg s2]) one_pos.le
  obtain ⟨Y, hY⟩ : ∃ Y, Y = κ * c1 * s2 + s1 * c2 := ⟨_, rfl⟩
  have XY : sin σ * Y = s2 ^ 2 - s1 ^ 2 := by rw [hs, hY]; linear_combination c1 ^ 2 * s2 ^ 2 * κκ + s2 ^ 2 * u1 - s1 ^ 2 * u2
  have Y1 : |Y| ≤ 1 := by
    have : Y ^ 2 + (κ * c1 * c2 - s1 * s2) ^ 2 = 1 := by rw [hY]; linear_combination (c1 ^ 2 * (c2 ^ 2 + s2 ^ 2)) * κκ + (c2 ^ 2 + s2 ^ 2) * u1 + u2
    exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (κ * c1 * c2 - s1 * s2)]) one_pos.le
  have dif : |D2 - D1| ≤ 2 / 100 * sin σ := by
    have fac : (D2 - D1) * (D2 + D1) = ep * (sin σ * Y) := by rw [XY]; linear_combination q2 - q1
    have h1 : |D2 - D1| * (D2 + D1) = |ep| * (sin σ * |Y|) := by
      rw [← abs_of_pos (show 0 < D2 + D1 by linarith), ← abs_mul, fac, abs_mul, abs_mul, abs_of_nonneg X0]
    have h2 : |ep| * (sin σ * |Y|) ≤ 206 / 10000 * (sin σ * 1) :=
      mul_le_mul (abs_le.mpr ⟨by linarith [eps0.1], by linarith [eps0.2]⟩) (mul_le_mul_of_nonneg_left Y1 X0) (by positivity) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left (show 196 / 100 ≤ D2 + D1 by linarith) (abs_nonneg (D2 - D1))
    linarith
  have main : 95 / 100 * sin σ ≤ D2 * (κ * c1 * s2) - D1 * (s1 * c2) := by
    have e : D2 * (κ * c1 * s2) - D1 * (s1 * c2) = D1 * sin σ + (D2 - D1) * (κ * c1 * s2) := by rw [hs]; ring
    have t : |κ * c1 * s2| ≤ 1 := by
      rw [abs_mul, abs_mul, κa, one_mul]
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul cb1 sb2 (abs_nonneg _) one_pos.le
        _ = 1 := one_mul 1
    have h1 : |(D2 - D1) * (κ * c1 * s2)| ≤ 2 / 100 * sin σ * 1 := by rw [abs_mul]; exact mul_le_mul dif t (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right b1 X0
    rw [e]
    linarith [(abs_le.mp h1).1]
  have cc0 : 0 < c1 * c2 := mul_pos c10 c20
  by_cases up : κ = -1 ∧ 0 ≤ J
  · have := mul_nonneg cc0.le up.2
    rw [up.1] at main ⊢
    linarith
  have far : κ = -1 → σ ≤ 29 / 10 ∨ 1 / 5 * (c1 * c2) ≤ sin σ := fun k => (far k).resolve_left fun q => up ⟨k, q⟩
  have small : c1 * c2 * |J| ≤ 9 / 10 * sin σ := by
    have h1 := mul_le_mul_of_nonneg_left hJ cc0.le
    rcases hκ with k | k
    · have half : 2 * (c1 * c2) ≤ 1 + cos σ := by
        have t : (κ * c1 * c2 - s1 * s2) ≤ 1 := by
          have : (κ * c1 * c2 - s1 * s2) ^ 2 ≤ 1 := by
            have : Y ^ 2 + (κ * c1 * c2 - s1 * s2) ^ 2 = 1 := by
                rw [hY]; linear_combination (c1 ^ 2 * (c2 ^ 2 + s2 ^ 2)) * κκ + (c2 ^ 2 + s2 ^ 2) * u1 + u2
            linarith [sq_nonneg Y]
          exact (abs_le_of_sq_le_sq' (by linarith) one_pos.le).2
        rw [hc, k] at *
        linarith
      obtain ⟨x, hx⟩ : ∃ x, x = σ / 2 := ⟨_, rfl⟩
      have hσ : σ = 2 * x := by rw [hx]; ring
      have x0 : 0 ≤ x := by linarith
      have x1 : x ≤ π / 2 := by linarith
      have cx : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) x1
      have tx : x * cos x ≤ sin x := by
        rcases eq_or_lt_of_le x1 with q | q
        · rw [q, cos_pi_div_two, sin_pi_div_two]; norm_num
        · have cp : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], q⟩
          have := le_tan x0 q
          rwa [tan_eq_sin_div_cos, le_div_iff₀ cp] at this
      have k1 : c1 * c2 * σ ≤ sin σ := by
        have k2 : c1 * c2 ≤ cos x ^ 2 := by rw [hσ, cos_two_mul] at half; linarith
        have k3 := mul_le_mul_of_nonneg_right k2 σ0
        have k4 := mul_le_mul_of_nonneg_left tx (show 0 ≤ 2 * cos x by linarith)
        rw [hσ, sin_two_mul]
        rw [hσ] at k3
        linarith
      linarith
    · rcases far k with k1 | k1
      · have c11 : c1 * c2 ≤ 1 := by
          have := mul_le_mul (abs_le.mp cb1).2 (abs_le.mp cb2).2 c20.le one_pos.le
          linarith
        have k2 : 5 / 100 * σ ≤ sin σ := by
          rcases le_total σ (π / 2) with q | q
          · have := mul_le_sin σ0 q
            refine le_trans (mul_le_mul_of_nonneg_right ?_ σ0) this
            rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d2]
          · have := mul_le_sin (x := π - σ) (by linarith) (by linarith)
            rw [sin_pi_sub] at this
            refine le_trans ?_ this
            have h2 : (63 / 100 : ℝ) ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d2]
            have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ π - σ by linarith)
            linarith [pi_gt_d2]
        have k3 := mul_le_mul_of_nonneg_right c11 (abs_nonneg J)
        linarith
      have k2 : c1 * c2 * σ ≤ c1 * c2 * (315 / 100) := mul_le_mul_of_nonneg_left (by linarith [pi_lt_d2]) cc0.le
      linarith
  have last : κ * c1 * c2 * J ≤ c1 * c2 * |J| := by
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, κa, one_mul, abs_of_pos c10, abs_of_pos c20]
  linarith

end ProjModel.Z6Geod
