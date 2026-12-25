import ProjProofs.LemmasA
import ProjModel.Gen.projections.ellip.s01

/-! # `ellip`: `somerc`, the Swiss oblique Mercator -/

namespace ProjModel.Gen.projections.ellip

open Real ProjModel.LotA

theorem asin_or_eq {v a : ℝ} (h : asin_or v = .ok a) : a = arcsin v := by
  unfold asin_or at h
  by_cases hv : |v| ≤ 1.00000000000001
  · rw [aasin_ok hv] at h; cases h; rfl
  · rw [aasin_error (not_le.mp hv)] at h; cases h

theorem asin_or_ok {v : ℝ} (h : |v| ≤ 1) : asin_or v = .ok (arcsin v) := by
  unfold asin_or; rw [aasin_of_le_one h]; rfl

/-- Mercator on the sphere, both ways. -/
theorem mercator_undo {p : ℝ} (h : |p| < π / 2) : 2 * (arctan (exp (log (tan (π / 4 + 1 / 2 * p)))) - π / 4) = p := by
  have hp := abs_lt.mp h
  rw [exp_log (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)), arctan_tan (by linarith) (by linarith)]
  ring

/-- The isometric latitude of the ellipsoid, as the source writes it. -/
noncomputable def iso (e hlf_e p : ℝ) : ℝ := log (tan (π / 4 + 1 / 2 * p)) - hlf_e * log ((1 + e * sin p) / (1 - e * sin p))

/-- The oblique part is undone exactly: when the inverse answers, the longitude is the one asked for, and the latitude
is one Newton step under `1e-10` past a point `z` of the same isometric latitude to that order. The hypotheses
keep the point within 90 degrees of the origin on the conformal sphere. -/
theorem Somerc.round_trip (self : Somerc ℝ) (lam phi x y lam' phi' : ℝ) (hc : self.c ≠ 0) (hkr : self.kr ≠ 0)
    (hp0 : self.sinp0 ^ 2 + self.cosp0 ^ 2 = 1)
    (hl : |self.c * lam| < π / 2) (ok : Somerc.forward self lam phi = .ok (x, y))
    (hfront : 0 < self.cosp0 * (cos (2 * arctan (exp (self.c * iso self.e self.hlf_e phi + self.k)) - π / 2) * cos (self.c * lam)) +
      self.sinp0 * sin (2 * arctan (exp (self.c * iso self.e self.hlf_e phi + self.k)) - π / 2))
    (inv : Somerc.inverse self x y = .ok (lam', phi')) :
    lam' = lam ∧ ∃ z, |phi' - z| < 1.0e-10 ∧ |(iso self.e self.hlf_e z - iso self.e self.hlf_e phi) *
      (1 - self.e * sin z * (self.e * sin z)) * cos z * self.rone_es| < 1.0e-10 := by
  unfold Somerc.forward at ok
  simp only [num_sin, num_cos, num_atan, num_exp, num_ln, num_tan, lit1, lit2, litHalf, fracPi2_real, fracPi4_real, pure_ok] at ok
  change (do
    let t1 ← asin_or (self.cosp0 * sin (2 * arctan (exp (self.c * iso self.e self.hlf_e phi + self.k)) - π / 2) -
      self.sinp0 * cos (2 * arctan (exp (self.c * iso self.e self.hlf_e phi + self.k)) - π / 2) * cos (self.c * lam))
    let t2 ← asin_or (cos (2 * arctan (exp (self.c * iso self.e self.hlf_e phi + self.k)) - π / 2) * sin (self.c * lam) / cos t1)
    Except.ok (self.kr * t2, self.kr * log (tan (π / 4 + 1 / 2 * t1)))) = _ at ok
  set w := self.c * iso self.e self.hlf_e phi + self.k with hw
  set q := 2 * arctan (exp w) - π / 2 with hq
  have hq1 : |q| < π / 2 := by
    have := arctan_pos.mpr (exp_pos w)
    have := arctan_lt_pi_div_two (exp w)
    rw [abs_lt]; constructor <;> linarith
  have hcq := cos_pos_of_abs hq1
  set l := self.c * lam with hld
  have hcl := cos_pos_of_abs hl
  have sq1 := sin_sq_add_cos_sq q
  have sl1 := sin_sq_add_cos_sq l
  set U := self.cosp0 * sin q - self.sinp0 * cos q * cos l with hU
  set V := cos q * sin l with hV
  set W := self.cosp0 * (cos q * cos l) + self.sinp0 * sin q with hWd
  have hsum : U ^ 2 + V ^ 2 + W ^ 2 = 1 := by
    rw [hU, hV, hWd]
    linear_combination (sin q ^ 2 + cos q ^ 2 * cos l ^ 2) * hp0 + sq1 + cos q ^ 2 * sl1
  have hU1 : |U| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [sq_nonneg V, mul_pos hfront hfront]
  have hU2 := abs_lt.mp hU1
  rw [asin_or_ok hU1.le] at ok
  simp only [ok_bind] at ok
  set u := arcsin U with hu
  have hu1 : |u| < π / 2 := abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr hU2.1, arcsin_lt_pi_div_two.mpr hU2.2⟩
  have hsu : sin u = U := sin_arcsin hU2.1.le hU2.2.le
  have hcu := cos_pos_of_abs hu1
  have hcu2 : cos u ^ 2 = V ^ 2 + W ^ 2 := by have := sin_sq_add_cos_sq u; rw [hsu] at this; linarith
  have hr : (V / cos u) ^ 2 + (W / cos u) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hcu2, div_self (by positivity)]
  have hW0 : 0 < W / cos u := div_pos hfront hcu
  have hV1 : |V / cos u| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [mul_pos hW0 hW0]
  have hV2 := abs_lt.mp hV1
  rw [asin_or_ok hV1.le] at ok
  cases ok
  have hsv : sin (arcsin (V / cos u)) = V / cos u := sin_arcsin hV2.1.le hV2.2.le
  have hcv : cos (arcsin (V / cos u)) = W / cos u := by
    rw [cos_arcsin, show 1 - (V / cos u) ^ 2 = (W / cos u) ^ 2 by linarith, sqrt_sq hW0.le]
  unfold Somerc.inverse at inv
  simp only [num_sin, num_cos, num_atan, num_exp, num_ln, num_tan, num_abs, lit1, lit2, litHalf, fracPi4_real, pure_ok, throw_error] at inv
  rw [mul_div_cancel_left₀ _ hkr, mul_div_cancel_left₀ _ hkr, mercator_undo hu1, hsu, hsv, hcv] at inv
  have e1 : self.cosp0 * U + self.sinp0 * cos u * (W / cos u) = sin q := by
    have : self.sinp0 * cos u * (W / cos u) = self.sinp0 * W := by field_simp
    rw [this, hU, hWd]; linear_combination sin q * hp0
  rw [e1, asin_or_ok (abs_sin_le_one _)] at inv
  simp only [ok_bind] at inv
  rw [arcsin_sin_abs hq1.le] at inv
  have e2 : cos u * (V / cos u) / cos q = sin l := by rw [hV]; field_simp
  rw [e2, asin_or_ok (abs_sin_le_one _)] at inv
  simp only [ok_bind] at inv
  rw [arcsin_sin_abs hl.le] at inv
  have e3 : log (tan (π / 4 + 1 / 2 * q)) = w := by
    have : π / 4 + 1 / 2 * q = arctan (exp w) := by rw [hq]; ring
    rw [this, tan_arctan, log_exp]
  have e4 : (self.k - w) / self.c = -iso self.e self.hlf_e phi := by rw [hw]; field_simp; ring
  rw [e3, e4] at inv
  obtain ⟨r, hr, -, hz⟩ := guard_loop (ε := Gen.engine.TransformError)
    (fun z => (-iso self.e self.hlf_e phi + log (tan (π / 4 + 1 / 2 * z)) - self.hlf_e * log ((1 + self.e * sin z) / (1 - self.e * sin z))) *
      (1 - self.e * sin z * (self.e * sin z)) * cos z * self.rone_es) (tol := 1.0e-10)
    (n := 6) (z0 := q) (fun a s => rfl) (by norm_num) (by norm_num) (I := Set.univ) trivial (fun _ _ => trivial)
  rw [hr] at inv
  simp only [ok_bind] at inv
  split at inv
  · cases inv
  · next h0 =>
    obtain ⟨z, -, e, hz⟩ := hz h0
    cases inv
    refine ⟨by rw [hld]; field_simp, z, ?_, ?_⟩
    · rw [e, sub_sub_cancel_left, abs_neg]; exact hz
    · have : iso self.e self.hlf_e z - iso self.e self.hlf_e phi = -iso self.e self.hlf_e phi + log (tan (π / 4 + 1 / 2 * z)) -
          self.hlf_e * log ((1 + self.e * sin z) / (1 - self.e * sin z)) := by unfold iso; ring
      rw [this]; exact hz

end ProjModel.Gen.projections.ellip
