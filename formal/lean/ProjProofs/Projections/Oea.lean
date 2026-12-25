import ProjProofs.LemmasA
import ProjModel.Gen.projections.oea.s02

/-! # `oea`: the oblated equal-area projection -/

namespace ProjModel.Gen.projections.oea

open Real ProjModel.LotA

theorem acos_or_ok {v : ℝ} (h : |v| ≤ 1) : acos_or v = .ok (arccos v) := by
  unfold acos_or; rw [aacos_ok (h.trans (by norm_num))]; rfl

theorem asin_or_ok {v : ℝ} (h : |v| ≤ 1) : asin_or v = .ok (arcsin v) := by
  unfold asin_or; rw [aasin_of_le_one h]; rfl

/-- `aatan2` gives the polar angle once the vector is longer than `1e-49`. -/
theorem aatan2_polar {a b r : ℝ} (h : a ^ 2 + b ^ 2 = r ^ 2) (hr : (1 : ℝ) / 10 ^ 49 ≤ r) :
    sin (Gen.projmath.aatan2 a b) = a / r ∧ cos (Gen.projmath.aatan2 a b) = b / r ∧
      Gen.projmath.aatan2 a b = Complex.arg ⟨b, a⟩ := by
  have h0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hn : ‖(⟨b, a⟩ : ℂ)‖ = r := by
    rw [Complex.norm_def, Complex.normSq_mk, show b * b + a * a = r ^ 2 by linarith, sqrt_sq h0.le]
  have e : Gen.projmath.aatan2 a b = Complex.arg ⟨b, a⟩ := by
    apply aatan2_eq
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    have h1 : a ^ 2 ≤ ((1 : ℝ) / 10 ^ 50) ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) hc.1.le 2
    have h2 : b ^ 2 ≤ ((1 : ℝ) / 10 ^ 50) ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hc.2.le 2
    have h3 : ((1 : ℝ) / 10 ^ 49) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
    norm_num at h1 h2 h3
    linarith
  have hne : (⟨b, a⟩ : ℂ) ≠ 0 := by rw [← norm_pos_iff, hn]; exact h0
  refine ⟨?_, ?_, e⟩
  · rw [e, Complex.sin_arg, hn]
  · rw [e, Complex.cos_arg hne, hn]

theorem cos_scaled {M r : ℝ} (hM : |M| ≤ π / 2) (hr : 0 < r) (hr1 : r ≤ 1) : cos M ≤ cos (M * r) ∧ |M * r| ≤ π / 2 := by
  have h : |M * r| ≤ |M| := by rw [abs_mul, abs_of_pos hr]; exact mul_le_of_le_one_right (abs_nonneg _) hr1
  refine ⟨?_, h.trans hM⟩
  rw [← cos_abs M, ← cos_abs (M * r)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h

/-- For `m ≥ 2` and `n ≥ 2` the forward never refuses, and the inverse undoes it exactly, everywhere but at the poles,
at the centre and at its antipode. -/
theorem Oea.round_trip (self : Oea ℝ) (lam phi C : ℝ) (hp0 : self.sp0 ^ 2 + self.cp0 ^ 2 = 1)
    (hm : 2 ≤ self.m) (hn : 2 ≤ self.n) (h1 : self.rm = 1 / self.m) (h2 : self.rn = 1 / self.n)
    (h3 : self.two_r_m = 2 * self.rm) (h4 : self.two_r_n = 2 * self.rn) (h5 : self.hm = 1 / 2 * self.m)
    (h6 : self.hn = 1 / 2 * self.n) (hphi : |phi| ≤ π / 2) (hcp : (1 : ℝ) / 10 ^ 49 ≤ cos phi) (hl1 : -π < lam) (hl2 : lam ≤ π)
    (hC : C = self.sp0 * sin phi + self.cp0 * cos phi * cos lam) (hC1 : C ^ 2 ≤ 1 - 1 / 10 ^ 98) :
    ∃ x y, Oea.forward self lam phi = .ok (x, y) ∧ Oea.inverse self x y = .ok (lam, phi) := by
  have hcp0 : 0 < cos phi := lt_of_lt_of_le (by positivity) hcp
  have sq1 := sin_sq_add_cos_sq phi
  have sl1 := sin_sq_add_cos_sq lam
  set S := √(1 - C ^ 2) with hS
  have hS0 : (1 : ℝ) / 10 ^ 49 ≤ S := le_sqrt_of_sq_le (by norm_num at hC1 ⊢; linarith)
  have hSp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  have hSq : S ^ 2 = 1 - C ^ 2 := sq_sqrt (by have : (0 : ℝ) < 1 / 10 ^ 98 := by positivity
                                              linarith)
  have hCa : |C| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg S]
  obtain ⟨a1, a2, -⟩ := aatan2_polar (a := cos phi * sin lam) (b := self.cp0 * sin phi - self.sp0 * cos phi * cos lam) (r := S)
    (by rw [hSq, hC]; linear_combination (sin phi ^ 2 + cos phi ^ 2 * cos lam ^ 2) * hp0 + sq1 + cos phi ^ 2 * sl1) hS0
  set a0 := Gen.projmath.aatan2 (cos phi * sin lam) (self.cp0 * sin phi - self.sp0 * cos phi * cos lam) with ha0
  set t := arccos C with ht
  have hsint : sin t = S := by rw [ht, sin_arccos]
  have hcost : cos t = C := cos_arccos (abs_le.mp hCa).1 (abs_le.mp hCa).2
  have ht0 : 0 ≤ t := arccos_nonneg C
  have htpi : t ≤ π := arccos_le_pi C
  set s := sin (1 / 2 * t) with hs
  have hcs0 : 0 ≤ cos (1 / 2 * t) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hs0 : 0 ≤ s := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hdbl : S = 2 * s * cos (1 / 2 * t) := by rw [← hsint, hs, ← sin_two_mul]; congr 1; ring
  have hsS : S ≤ 2 * s := by rw [hdbl]; exact mul_le_of_le_one_right (by linarith) (cos_le_one _)
  have hsp : 0 < s := by linarith
  have hcs : 0 < cos (1 / 2 * t) := by
    rcases hcs0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hdbl; linarith
  have hs1 : s < 1 := by have := sin_sq_add_cos_sq (1 / 2 * t); rw [← hs] at this; nlinarith
  set A := a0 + self.theta with hA
  have hM1 : |s * sin A| < 1 := by
    rw [abs_mul, abs_of_pos hsp]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hsp.le (abs_sin_le_one A)) hs1
  have hM2 := abs_lt.mp hM1
  set M := arcsin (s * sin A) with hM
  have hsM : sin M = s * sin A := sin_arcsin hM2.1.le hM2.2.le
  have hMa : |M| < π / 2 := abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr hM2.1, arcsin_lt_pi_div_two.mpr hM2.2⟩
  have hcM := cos_pos_of_abs hMa
  have hm0 : 0 < self.m := by linarith
  have hn0 : 0 < self.n := by linarith
  have r1 : 0 < self.two_r_m ∧ self.two_r_m ≤ 1 := by
    rw [h3, h1]; exact ⟨by positivity, by rw [mul_one_div, div_le_one hm0]; exact hm⟩
  have r2 : 0 < self.two_r_n ∧ self.two_r_n ≤ 1 := by
    rw [h4, h2]; exact ⟨by positivity, by rw [mul_one_div, div_le_one hn0]; exact hn⟩
  obtain ⟨m1, m2⟩ := cos_scaled hMa.le r1.1 r1.2
  have hcMr : 0 < cos (M * self.two_r_m) := hcM.trans_le m1
  have hN1 : |s * cos A * cos M / cos (M * self.two_r_m)| < 1 := by
    rw [abs_div, abs_of_pos hcMr, div_lt_one hcMr, abs_mul, abs_mul, abs_of_pos hsp, abs_of_pos hcM]
    have : s * |cos A| < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hsp.le (abs_cos_le_one A)) hs1
    exact lt_of_lt_of_le ((mul_lt_iff_lt_one_left hcM).mpr this) m1
  have hN2 := abs_lt.mp hN1
  set N := arcsin (s * cos A * cos M / cos (M * self.two_r_m)) with hN
  have hsN : sin N = s * cos A * cos M / cos (M * self.two_r_m) := sin_arcsin hN2.1.le hN2.2.le
  have hNa : |N| < π / 2 := abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr hN2.1, arcsin_lt_pi_div_two.mpr hN2.2⟩
  have hcN := cos_pos_of_abs hNa
  obtain ⟨n1, n2⟩ := cos_scaled hNa.le r2.1 r2.2
  have hcNr : 0 < cos (N * self.two_r_n) := hcN.trans_le n1
  refine ⟨self.m * sin (M * self.two_r_m) * cos N / cos (N * self.two_r_n), self.n * sin (N * self.two_r_n), ?_, ?_⟩
  · unfold Oea.forward
    simp only [num_sin, num_cos, litHalf, pure_ok]
    rw [← ha0, ← hC, acos_or_ok hCa]
    simp only [ok_bind]
    rw [← ht, ← hs, ← hA, asin_or_ok hM1.le]
    simp only [ok_bind]
    rw [← hM, asin_or_ok hN1.le]
    rfl
  · unfold Oea.inverse
    simp only [num_sin, num_cos, num_hypot, litHalf, lit2, pure_ok]
    have e1 : self.n * sin (N * self.two_r_n) * self.rn = sin (N * self.two_r_n) := by rw [h2]; field_simp
    have e2 : self.hn * (N * self.two_r_n) = N := by rw [h6, h4, h2]; field_simp
    have e3 : self.m * sin (M * self.two_r_m) * cos N / cos (N * self.two_r_n) * self.rm * cos (N * self.two_r_n) / cos N =
        sin (M * self.two_r_m) := by rw [h1]; field_simp
    have e4 : self.hm * (M * self.two_r_m) = M := by rw [h5, h3, h1]; field_simp
    rw [e1, asin_or_ok (abs_sin_le_one _)]
    simp only [ok_bind]
    rw [arcsin_sin_abs n2, e2, e3, asin_or_ok (abs_sin_le_one _)]
    simp only [ok_bind]
    rw [arcsin_sin_abs m2, e4]
    have e5 : 2 * sin M = 2 * s * sin A := by rw [hsM]; ring
    have e6 : 2 * sin N * cos (M * self.two_r_m) / cos M = 2 * s * cos A := by rw [hsN]; field_simp
    rw [e5, e6]
    have hn3 : (2 * s * sin A) ^ 2 + (2 * s * cos A) ^ 2 = (2 * s) ^ 2 := by
      linear_combination (2 * s) ^ 2 * sin_sq_add_cos_sq A
    obtain ⟨b1, b2, -⟩ := aatan2_polar hn3 (hS0.trans hsS)
    set B := Gen.projmath.aatan2 (2 * s * sin A) (2 * s * cos A) with hB
    have hs2 : (2 * s) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hs2] at b1 b2
    have c1 : sin (B - self.theta) = sin a0 := by
      rw [sin_sub, b1, b2, ← sin_sub, hA, add_sub_cancel_right]
    have c2 : cos (B - self.theta) = cos a0 := by
      rw [cos_sub, b1, b2, ← cos_sub, hA, add_sub_cancel_right]
    rw [hn3, sqrt_sq (by linarith), show 1 / 2 * (2 * s) = s by ring, asin_or_ok (by rw [abs_of_pos hsp]; exact hs1.le)]
    simp only [ok_bind]
    rw [hs, arcsin_sin_abs (by rw [abs_of_nonneg (by linarith)]; linarith), show 2 * (1 / 2 * t) = t by ring, hsint, hcost, c1, c2, a1, a2]
    have d1 : self.sp0 * C + self.cp0 * S * ((self.cp0 * sin phi - self.sp0 * cos phi * cos lam) / S) = sin phi := by
      have : self.cp0 * S * ((self.cp0 * sin phi - self.sp0 * cos phi * cos lam) / S) =
        self.cp0 * (self.cp0 * sin phi - self.sp0 * cos phi * cos lam) := by field_simp
      rw [this, hC]; linear_combination sin phi * hp0
    have d2 : S * (cos phi * sin lam / S) = cos phi * sin lam := by field_simp
    have d3 : self.cp0 * C - self.sp0 * S * ((self.cp0 * sin phi - self.sp0 * cos phi * cos lam) / S) = cos phi * cos lam := by
      have : self.sp0 * S * ((self.cp0 * sin phi - self.sp0 * cos phi * cos lam) / S) =
        self.sp0 * (self.cp0 * sin phi - self.sp0 * cos phi * cos lam) := by field_simp
      rw [this, hC]; linear_combination cos phi * cos lam * hp0
    rw [d1, d2, d3, asin_or_ok (abs_sin_le_one _)]
    simp only [ok_bind]
    rw [arcsin_sin_abs hphi, (aatan2_polar (a := cos phi * sin lam) (b := cos phi * cos lam) (r := cos phi)
      (by linear_combination cos phi ^ 2 * sl1) hcp).2.2, arg_polar hcp0 hl1 hl2]

end ProjModel.Gen.projections.oea
