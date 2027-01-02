import ProjProofs.LemmasA
import ProjModel.Gen.projections.hourglass.s01

/-! # `hourglass`, on the sphere -/

namespace ProjModel.Gen.projections.hourglass

open Real ProjModel.LotA

/-- The two exponents of the source undo each other. -/
theorem pow_undo {a n : ℝ} (ha : 0 < a) (hn : 0 < n) : (a ^ (n / (n + 1))) ^ ((n + 1) / n) = a := by
  rw [← rpow_mul ha.le]
  have : n / (n + 1) * ((n + 1) / n) = 1 := by field_simp
  rw [this, rpow_one]

/-- On the sphere the round trip is exact, off the line `|y| <= 1e-8` that the source sends to the origin. -/
theorem Hourglass.round_trip (self : Hourglass ℝ) (lam phi x y : ℝ) (he : self.ellips = false) (hn : 0 < self.n)
    (hnp : self.np1 = self.n + 1) (hs : 0 < self.sqrts) (hl : 0 < self.l) (hq : 0 < self.qp)
    (h1 : self.l_nm1_n = self.l ^ ((self.n - 1) / self.n)) (h2 : self.l_1mn = self.l ^ (1 - self.n))
    (h : |phi| ≤ π / 2) (h0 : phi ≠ 0) (hin : self.outinvalid = 1) (hlam : |lam| ≤ π)
    (ok : Hourglass.forward self lam phi = .ok (x, y)) (hy : ORIGIN_Y < |y|) :
    Hourglass.inverse self x y = .ok (lam, phi) := by
  have hpi := pi_pos
  have hp := abs_le.mp h
  set S := |sin phi| with hS
  have hS0 : 0 < S := by
    rw [hS, abs_pos]; intro h; apply h0
    rw [← arcsin_sin hp.1 hp.2, h, arcsin_zero]
  have hS1 : S ≤ 1 := abs_sin_le_one phi
  have hnp0 : 0 < self.n + 1 := by linarith
  set P := π / 2 * (self.n + 1) / self.n * self.l ^ ((1 - self.n) / self.n) * (self.qp * S) with hP
  set R := π / 2 * (self.n + 1) / self.n * self.l ^ (self.n - 1) * (self.qp * S) with hR
  have hP0 : 0 < P := by positivity
  have hR0 : 0 < R := by positivity
  set sg : ℝ := if phi ≥ 0 then 1 else -1 with hsg
  have hsg2 : sg * sg = 1 := by rw [hsg]; split <;> norm_num
  have hsga : |sg| = 1 := by rw [hsg]; split <;> norm_num
  have hf : Hourglass.forward self lam phi = .ok (lam / self.sqrts / π * R ^ (1 / (self.n + 1)), sg * self.sqrts * P ^ (self.n / (self.n + 1))) := by
    unfold Hourglass.forward
    simp only [he, Bool.false_eq_true, ite_false, num_abs, num_sin, num_pi, num_powf, fracPi2_real, lit0, lit1, hnp]
    rfl
  rw [hf] at ok; cases ok
  have hya : |sg * self.sqrts * P ^ (self.n / (self.n + 1))| = self.sqrts * P ^ (self.n / (self.n + 1)) := by
    rw [abs_mul, abs_mul, hsga, one_mul, abs_of_pos hs, abs_of_pos (by positivity)]
  have hpw : 0 < P ^ (self.n / (self.n + 1)) := by positivity
  have hsgy : (if sg * self.sqrts * P ^ (self.n / (self.n + 1)) ≥ 0 then (1 : ℝ) else -1) = sg := by
    by_cases hh : phi ≥ 0
    · have e : sg = 1 := by rw [hsg, ite_eq_left hh]
      rw [e, ite_eq_left (by positivity)]
    · have e : sg = -1 := by rw [hsg, ite_eq_right hh]
      rw [e, ite_eq_right]
      rw [not_le, mul_assoc]; nlinarith [mul_pos hs hpw]
  have e1 : (self.sqrts * P ^ (self.n / (self.n + 1)) / self.sqrts) ^ ((self.n + 1) / self.n) = P := by
    rw [mul_div_cancel_left₀ _ hs.ne', pow_undo hP0 hn]
  have l1 : self.l ^ ((1 - self.n) / self.n) * self.l ^ ((self.n - 1) / self.n) = 1 := by
    rw [← rpow_add hl, show (1 - self.n) / self.n + (self.n - 1) / self.n = 0 by field_simp; ring, rpow_zero]
  have l2 : self.l ^ (self.n - 1) * self.l ^ (1 - self.n) = 1 := by
    rw [← rpow_add hl, show self.n - 1 + (1 - self.n) = 0 by ring, rpow_zero]
  have e2 : P * self.n / (self.n + 1) / π * 2 / self.qp * self.l_nm1_n = S := by
    rw [h1, hP]
    have : π / 2 * (self.n + 1) / self.n * self.l ^ ((1 - self.n) / self.n) * (self.qp * S) * self.n / (self.n + 1) / π * 2 / self.qp *
      self.l ^ ((self.n - 1) / self.n) = S * (self.l ^ ((1 - self.n) / self.n) * self.l ^ ((self.n - 1) / self.n)) := by field_simp
    rw [this, l1, mul_one]
  have e3 : self.n / (self.n + 1) / π * 2 / self.qp * self.l_1mn / S = R⁻¹ := by
    rw [h2, hR]; apply eq_inv_of_mul_eq_one_left
    have : self.n / (self.n + 1) / π * 2 / self.qp * self.l ^ (1 - self.n) / S *
      (π / 2 * (self.n + 1) / self.n * self.l ^ (self.n - 1) * (self.qp * S)) = self.l ^ (self.n - 1) * self.l ^ (1 - self.n) := by field_simp
    rw [this, l2]
  have e4 : lam / self.sqrts / π * R ^ (1 / (self.n + 1)) * π * self.sqrts * (R⁻¹) ^ (1 / (self.n + 1)) = lam := by
    rw [inv_rpow hR0.le]
    have : R ^ (1 / (self.n + 1)) ≠ 0 := by positivity
    field_simp
  have e5 : arcsin S * sg = phi := by
    by_cases hh : phi ≥ 0
    · rw [hsg, ite_eq_left hh, hS, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hh (by linarith)), arcsin_sin hp.1 hp.2, mul_one]
    · have hh := not_le.mp hh
      rw [hsg, ite_eq_right (not_le.mpr hh), hS, abs_of_neg (sin_neg_of_neg_of_neg_pi_lt hh (by linarith)), arcsin_neg, arcsin_sin hp.1 hp.2]
      ring
  unfold Hourglass.inverse LAM_SLOP
  simp only [he, Bool.false_eq_true, ite_false, num_abs, num_pi, num_powf, num_asin, num_ofInt, lit0, lit1, lit2, hnp, hin, hya, pure_ok, throw_error]
  rw [hya] at hy
  rw [ite_eq_right (not_le.mpr hy), hsgy, e1, e2, ite_eq_right (not_lt.mpr hS1), e3, e4, e5, ite_eq_left (by norm_num), ite_eq_right]
  rw [not_lt]; push_cast; norm_num; linarith

end ProjModel.Gen.projections.hourglass
