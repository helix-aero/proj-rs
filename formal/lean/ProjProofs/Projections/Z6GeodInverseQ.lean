import ProjProofs.Projections.Z6GeodInverseP

/-! # `geodesic`: two near azimuths have near residuals -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

/-- Two angles are as near as their vectors. -/
theorem z6_turn_apart {θ θ' R R' D : ℝ} (hR : 0 < R) (h : |θ - θ'| ≤ π) (D0 : 0 ≤ D)
    (hD : (R * cos θ - R' * cos θ') ^ 2 + (R * sin θ - R' * sin θ') ^ 2 ≤ D ^ 2) (hR' : 0 ≤ R') : |θ - θ'| ≤ π * (D / R) := by
  obtain ⟨c, hc⟩ : ∃ c, c = cos (θ - θ') := ⟨_, rfl⟩
  have e : (R * cos θ - R' * cos θ') ^ 2 + (R * sin θ - R' * sin θ') ^ 2 = R ^ 2 + R' ^ 2 - 2 * (R * R') * c := by
    rw [hc, cos_sub]; linear_combination R ^ 2 * sin_sq_add_cos_sq θ + R' ^ 2 * sin_sq_add_cos_sq θ'
  rw [e] at hD
  have c0 : -1 ≤ c := by rw [hc]; exact neg_one_le_cos _
  have c1 : c ≤ 1 := by rw [hc]; exact cos_le_one _
  have R2 := sq_nonneg R
  have key : R ^ 2 * (2 - 2 * c) ≤ 4 * D ^ 2 := by
    rcases le_or_gt 0 c with w | w
    · have h1 : R ^ 2 * (1 - c ^ 2) ≤ D ^ 2 := by
        have : R ^ 2 * (1 - c ^ 2) + (R' - R * c) ^ 2 = R ^ 2 + R' ^ 2 - 2 * (R * R') * c := by ring
        linarith [sq_nonneg (R' - R * c)]
      have h2 : R ^ 2 * (1 - c) ≤ R ^ 2 * (1 - c ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) R2
      have h3 : 0 ≤ R ^ 2 * (1 - c) := mul_nonneg R2 (by linarith)
      linarith
    · have h1 : R * R' * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hR.le hR') w.le
      have h2 : R ^ 2 * (2 - 2 * c) ≤ R ^ 2 * 4 := mul_le_mul_of_nonneg_left (by linarith) R2
      linarith [sq_nonneg R']
  obtain ⟨x, hx⟩ : ∃ x, x = |θ - θ'| / 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : x ≤ π / 2 := by rw [hx]; linarith
  have cx : c = 1 - 2 * sin x ^ 2 := by
    rw [hc, ← cos_abs, show |θ - θ'| = 2 * x by rw [hx]; ring, cos_two_mul]; linear_combination 2 * sin_sq_add_cos_sq x
  have s0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi x0 (by linarith [pi_pos])
  have k2 : R * sin x ≤ D := by
    refine (abs_le_of_sq_le_sq' ?_ D0).2
    rw [cx] at key; linarith
  have k3 := mul_le_sin x0 x1
  have k4 : sin x ≤ D / R := by rw [le_div_iff₀ hR]; linarith
  have k5 := mul_le_mul_of_nonneg_left (k3.trans k4) (show 0 ≤ π by positivity)
  rw [show |θ - θ'| = 2 * x by rw [hx]; ring]
  rwa [show π * (2 / π * x) = 2 * x by field_simp] at k5

theorem z6_series5_slow {C : ℕ → ℝ} {K : ℝ} (h : ∑ l ∈ Finset.range 5, |C (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ K) (t u : ℝ) :
    |series5 C u - series5 C t| ≤ K * |u - t| := by
  unfold series5
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_)
    ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))))
  rw [← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sin_sub_sin_le _ _).trans (le_of_eq ?_)) (abs_nonneg _)
  rw [show ((l + 1 : ℕ) : ℝ) * (2 * u) - ((l + 1 : ℕ) : ℝ) * (2 * t) = ((l + 1 : ℕ) : ℝ) * 2 * (u - t) by ring, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * 2 by positivity)]

theorem z6_series5_apart {C : ℕ → ℝ} {K θ θ' R R' D : ℝ} (h : ∑ l ∈ Finset.range 5, |C (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ K) (K0 : 0 ≤ K)
    (hR : 0 < R) (D0 : 0 ≤ D) (hD : (R * cos θ - R' * cos θ') ^ 2 + (R * sin θ - R' * sin θ') ^ 2 ≤ D ^ 2) (hR' : 0 ≤ R') :
    |series5 C θ - series5 C θ'| ≤ K * (π * (D / R)) := by
  have pp := pi_pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round ((θ - θ') / (2 * π)) := ⟨_, rfl⟩
  have r := abs_sub_round ((θ - θ') / (2 * π))
  have near : |θ - (θ' + k * (2 * π))| ≤ π := by
    rw [show θ - (θ' + k * (2 * π)) = 2 * π * ((θ - θ') / (2 * π) - k) by field_simp; ring, abs_mul, abs_of_pos (show 0 < 2 * π by positivity), hk]
    nlinarith
  have same : series5 C (θ' + k * (2 * π)) = series5 C θ' := by
    unfold series5
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ((l + 1 : ℕ) : ℝ) * (2 * (θ' + k * (2 * π))) = ((l + 1 : ℕ) : ℝ) * (2 * θ') + ((((l + 1 : ℕ) : ℤ) * 2 * k : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, sin_add_int_mul_two_pi]
  have a := z6_turn_apart hR near D0 (by rw [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]; exact hD) hR'
  rw [← same]
  exact (z6_series5_slow h _ _).trans (mul_le_mul_of_nonneg_left a K0)

/-- The sum of the sizes of the slopes of a polynomial in the third flattening. -/
def wt (A : List Mono) : ℚ := A.foldr (fun a s => |a.1| * a.2.1 + s) 0

theorem z6_ev_slow {e e' c n : ℝ} (h1 : |e| ≤ 1) (h2 : |e'| ≤ 1) (hc : |c| ≤ 1) (hn : |n| ≤ 1) (A : List Mono) :
    |ev e c n A - ev e' c n A| ≤ wt A * |e - e'| := by
  have pow (i : ℕ) : |e ^ i - e' ^ i| ≤ i * |e - e'| := by
    induction i with
    | zero => simp
    | succ m ih =>
      rw [show e ^ (m + 1) - e' ^ (m + 1) = e * (e ^ m - e' ^ m) + (e - e') * e' ^ m by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow]
      have a1 := mul_le_mul h1 ih (abs_nonneg _) one_pos.le
      have a2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := m) (abs_nonneg e') h2) (abs_nonneg (e - e'))
      push_cast; linarith
  induction A with
  | nil => simp [ev, wt]
  | cons a A ih =>
    obtain ⟨q, i, j, k⟩ := a
    have e1 : ev e c n ((q, i, j, k) :: A) - ev e' c n ((q, i, j, k) :: A) = q * (e ^ i - e' ^ i) * (c ^ j * n ^ k) + (ev e c n A - ev e' c n A) := by
      simp only [ev]; ring
    have e2 : ((wt ((q, i, j, k) :: A) : ℚ) : ℝ) = |(q : ℝ)| * i + wt A := by simp [wt]
    rw [e1, e2, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_mul]
    have b : |c ^ j * n ^ k| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_pow]; exact mul_le_one₀ (pow_le_one₀ (abs_nonneg c) hc) (by positivity) (pow_le_one₀ (abs_nonneg n) hn)
    calc _ ≤ |(q : ℝ)| * (i * |e - e'|) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (pow i) (abs_nonneg _)) b (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem z6_lon_coefs {e n : ℝ} (he : |e| ≤ 1 / 100) (hn : |n| ≤ 1 / 100) : |A3 e n| ≤ 102 / 100 ∧
    ∑ l ∈ Finset.range 5, |C3 e n (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ 1 / 100 := by
  have p (A : List Mono) (m : ℕ) (K : ℚ) (h : small m K A = true) : |ev e 0 n A| ≤ K * (1 / 100) ^ m := x3_p_small he hn le_rfl (by simp) m K A h
  have a0 := p a3 0 (102 / 100) (by decide +kernel)
  have a1 := p (c3 1) 1 (26 / 100) (by decide +kernel)
  have a2 := p (c3 2) 2 (7 / 100) (by decide +kernel)
  have a3 := p (c3 3) 2 (7 / 100) (by decide +kernel)
  have a4 := p (c3 4) 2 (7 / 100) (by decide +kernel)
  have a5 := p (c3 5) 2 (7 / 100) (by decide +kernel)
  unfold A3 C3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num at a0 a1 a2 a3 a4 a5 ⊢
  exact ⟨a0, by linarith⟩

/-- The two series of the longitude move slowly with their first number. -/
theorem z6_lon_slow {e e' n : ℝ} (h1 : |e| ≤ 1 / 100) (h2 : |e'| ≤ 1 / 100) (hn : |n| ≤ 1 / 100) (t : ℝ) :
    |A3 e n - A3 e' n| ≤ 4 * |e - e'| ∧ |series5 (C3 e n) t - series5 (C3 e' n) t| ≤ 10 * |e - e'| := by
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have p (A : List Mono) (K : ℚ) (h : wt A ≤ K) : |ev e 0 n A - ev e' 0 n A| ≤ K * |e - e'| :=
    (z6_ev_slow (by linarith) (by linarith) z (by linarith) A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _))
  refine ⟨by have := p a3 4 (by decide +kernel); exact_mod_cast this, ?_⟩
  have c (l : ℕ) (hl : l ∈ Finset.range 5) : |C3 e n (l + 1) - C3 e' n (l + 1)| ≤ 2 * |e - e'| := by
    have h := Finset.mem_range.mp hl
    have : wt (c3 (l + 1)) ≤ 2 := by interval_cases l <;> decide +kernel
    have := p _ 2 this; exact_mod_cast this
  unfold series5
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum (g := fun _ => 2 * |e - e'|) fun l hl => ?_) (by simp; linarith))
  rw [← sub_mul, abs_mul]
  calc _ ≤ 2 * |e - e'| * 1 := mul_le_mul (c l hl) (abs_sin_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem z6_third_slow {k k' : ℝ} (h1 : |k| ≤ 3 / 100) (h2 : |k'| ≤ 3 / 100) : |third k - third k'| ≤ |k - k'| := by
  have val (x : ℝ) (h : |x| ≤ 3 / 100) : ∃ r, 98 / 100 ≤ r ∧ r ^ 2 = 1 + x ∧ third x = (r - 1) / (r + 1) := by
    obtain ⟨a, b⟩ := abs_le.mp h
    have r0 : 98 / 100 ≤ √(1 + x) := le_sqrt_of_sq_le (by linarith)
    refine ⟨√(1 + x), r0, sq_sqrt (by linarith), ?_⟩
    obtain ⟨r, hr⟩ : ∃ r, r = √(1 + x) := ⟨_, rfl⟩
    have r2 : r ^ 2 = 1 + x := by rw [hr]; exact sq_sqrt (by linarith)
    unfold third
    rw [← hr] at r0 ⊢
    have q : r + 1 ≠ 0 := by linarith
    rw [show x = r ^ 2 - 1 by linarith, show 2 * (1 + r) + (r ^ 2 - 1) = (r + 1) * (r + 1) by ring, show r ^ 2 - 1 = (r - 1) * (r + 1) by ring,
      mul_div_mul_right _ _ q]
  obtain ⟨r, a1, a2, a3⟩ := val k h1
  obtain ⟨r', b1, b2, b3⟩ := val k' h2
  have q1 : 0 < r + 1 := by linarith
  have q2 : 0 < r' + 1 := by linarith
  have e1 : third k - third k' = (k - k') * (2 / ((r + 1) * (r' + 1) * (r + r'))) := by
    have q3 : r + r' ≠ 0 := by linarith
    rw [a3, b3, show k - k' = (r - r') * (r + r') by linear_combination b2 - a2]
    field_simp; ring
  have big : 2 ≤ (r + 1) * (r' + 1) * (r + r') := by
    have h3 := mul_le_mul (show 198 / 100 ≤ r + 1 by linarith) (show 198 / 100 ≤ r' + 1 by linarith) (by norm_num) q1.le
    have h4 := mul_le_mul h3 (show 196 / 100 ≤ r + r' by linarith) (by norm_num) (mul_pos q1 q2).le
    linarith
  rw [e1, abs_mul, abs_of_nonneg (show 0 ≤ 2 / ((r + 1) * (r' + 1) * (r + r')) by positivity)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by linarith)).mpr big)

end ProjModel.Z6Geod
