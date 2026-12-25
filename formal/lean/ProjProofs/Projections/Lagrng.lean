import ProjProofs.LemmasA
import ProjModel.Gen.projections.lagrng.s01

/-! # `lagrng`: the Lagrange projection -/

namespace ProjModel.Gen.projections.lagrng

open Real ProjModel.LotA

/-- `atan` of the root the source takes is the latitude, half and shifted. -/
theorem lat_of_ratio {phi : ℝ} (h : |phi| < π / 2) :
    2 * arctan (√((1 + sin phi) / (1 - sin phi))) - π / 2 = phi := by
  have hp := abs_lt.mp h
  have hs := abs_lt.mp (abs_sin_lt_one h)
  have h1 : 0 < cos (phi / 2 + π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < sin (phi / 2 + π / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c2 := cos_two_mul (phi / 2 + π / 4)
  have e : cos (2 * (phi / 2 + π / 4)) = -sin phi := by
    rw [show 2 * (phi / 2 + π / 4) = phi + π / 2 by ring, cos_add_pi_div_two]
  rw [e] at c2
  have s2 := sin_sq_add_cos_sq (phi / 2 + π / 4)
  have e3 : (1 + sin phi) / (1 - sin phi) = tan (phi / 2 + π / 4) ^ 2 := by
    rw [tan_eq_sin_div_cos, div_pow, div_eq_div_iff (by linarith) (by positivity)]
    nlinarith
  rw [e3, sqrt_sq (tan_eq_sin_div_cos (phi / 2 + π / 4) ▸ by positivity), arctan_tan (by linarith) (by linarith)]
  ring

theorem Lagrange.round_trip (self : Lagrange ℝ) (lam phi x y : ℝ) (hw : 0 < self.w) (hrw : self.rw = 1 / self.w)
    (hhrw : self.hrw = 1 / 2 * self.rw) (hhw : self.hw = 1 / 2 * self.w) (ha : 0 < self.a1) (ha2 : self.a2 = self.a1 * self.a1)
    (h : |phi| < π / 2) (h1 : TOL ≤ |(|sin phi| - 1)|) (hl : |lam * self.rw| < π)
    (ok : Lagrange.forward self lam phi = .ok (x, y)) (hy : TOL ≤ |(|y| - 2)|) (hc : TOL ≤ |(2 + y) * (2 - y) - x * x|) :
    Lagrange.inverse self x y = .ok (lam, phi) := by
  have hs := abs_lt.mp (abs_sin_lt_one h)
  have hl' := abs_lt.mp hl
  unfold Lagrange.forward at ok
  simp only [num_abs, num_sin, num_cos, num_powf, lit0, lit1, lit2, litHalf, not_lt.mpr h1, ite_false, pure_ok, throw_error] at ok
  set q := (1 + sin phi) / (1 - sin phi) with hq
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  set v := self.a1 * q ^ self.hrw with hv
  have hv0 : 0 < v := by positivity
  set L := lam * self.rw with hL
  split at ok
  · cases ok
  · next h2 =>
    have hT : (0 : ℝ) < TOL := by unfold TOL; norm_num
    have hc0 : 0 < 1 / 2 * (v + 1 / v) + cos L := lt_of_lt_of_le hT (not_lt.mp h2)
    cases ok
    set c := 1 / 2 * (v + 1 / v) + cos L with hcd
    have s1 := sin_sq_add_cos_sq L
    have hvi : v * (1 / v) = 1 := by field_simp
    set i := 1 / v with hi
    have hi0 : 0 < i := by positivity
    unfold Lagrange.inverse
    simp only [num_abs, num_atan, num_powf, num_atan2, lit2, lit4, not_lt.mpr hy, not_lt.mpr hc, ite_false, pure_ok, throw_error, fracPi2_real]
    have e1 : (2 + (v - i) / c) * (2 - (v - i) / c) - 2 * sin L / c * (2 * sin L / c) = 8 / c * cos L := by
      field_simp
      rw [hcd]
      linear_combination (4 : ℝ) * hvi - 4 * s1
    have e2 : 4 * (2 * sin L / c) = 8 / c * sin L := by ring
    have e3 : (2 + (v - i) / c) * (2 + (v - i) / c) + 2 * sin L / c * (2 * sin L / c) = 4 * (v ^ 2 + 2 * v * cos L + 1) / c ^ 2 := by
      field_simp
      rw [hcd]
      linear_combination (4 : ℝ) * s1
    have e4 : (2 - (v - i) / c) * (2 - (v - i) / c) + 2 * sin L / c * (2 * sin L / c) = 4 * (i ^ 2 + 2 * i * cos L + 1) / c ^ 2 := by
      field_simp
      rw [hcd]
      linear_combination (4 : ℝ) * s1
    have e5 : i ^ 2 + 2 * i * cos L + 1 = i ^ 2 * (v ^ 2 + 2 * v * cos L + 1) := by
      linear_combination (-(v * i) - 1 - 2 * i * cos L) * hvi
    have hpos : 0 < v ^ 2 + 2 * v * cos L + 1 := by
      have : -1 < cos L := by
        rw [← cos_pi, ← cos_abs L]; exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl hl
      nlinarith [sq_nonneg (v - 1)]
    have e6 : 4 * (v ^ 2 + 2 * v * cos L + 1) / c ^ 2 / (self.a2 * (4 * (i ^ 2 * (v ^ 2 + 2 * v * cos L + 1)) / c ^ 2)) = (q ^ self.hrw) ^ 2 := by
      have h3 : 4 * (v ^ 2 + 2 * v * cos L + 1) / c ^ 2 / (self.a2 * (4 * (i ^ 2 * (v ^ 2 + 2 * v * cos L + 1)) / c ^ 2)) = v ^ 2 / self.a2 := by
        rw [hi]; have : self.a2 ≠ 0 := by rw [ha2]; positivity
        generalize v ^ 2 + 2 * v * cos L + 1 = K at hpos ⊢
        field_simp
      rw [h3, ha2, hv]; field_simp
    have e7 : ((q ^ self.hrw) ^ 2) ^ self.hw = √q := by
      rw [← rpow_natCast, ← rpow_mul hq0.le, ← rpow_mul hq0.le, sqrt_eq_rpow]
      congr 1; rw [hhrw, hhw, hrw]; push_cast; field_simp
    rw [e1, e2, e3, e4, e5, e6, e7, arg_polar (by positivity) hl'.1 hl'.2.le, lat_of_ratio h]
    congr 2; rw [hL, hrw]; field_simp

end ProjModel.Gen.projections.lagrng
