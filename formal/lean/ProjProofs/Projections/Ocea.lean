import ProjProofs.LemmasA
import ProjModel.Gen.projections.ocea.s01

/-! # `ocea`: the oblique cylindrical equal-area projection -/

namespace ProjModel.Gen.projections.ocea

open Real ProjModel.LotA

/-- The polar angle of `(B, A)`, as the source takes it: `atan (A / B)`, half a turn further when `B < 0`. -/
theorem half_turn_atan {A B : ℝ} (hB : B ≠ 0) :
    √(A ^ 2 + B ^ 2) * cos (if B < 0 then arctan (A / B) + π else arctan (A / B)) = B ∧
      √(A ^ 2 + B ^ 2) * sin (if B < 0 then arctan (A / B) + π else arctan (A / B)) = A := by
  have h1 : √(1 + (A / B) ^ 2) = √(A ^ 2 + B ^ 2) / |B| := by
    rw [← sqrt_sq_eq_abs, ← sqrt_div (by positivity)]; congr 1; field_simp; ring
  have h2 : 0 < √(A ^ 2 + B ^ 2) := sqrt_pos.mpr (by positivity)
  have hB' : |B| ≠ 0 := abs_ne_zero.mpr hB
  split
  · next h =>
    rw [cos_add_pi, sin_add_pi, cos_arctan, sin_arctan, h1, abs_of_neg h]
    constructor <;> field_simp
  · next h =>
    have h : 0 < B := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hB)
    rw [cos_arctan, sin_arctan, h1, abs_of_pos h]
    constructor <;> field_simp

/-- Exact for every latitude and longitude but the poles and the meridian at 90 degrees from the origin, where the
source divides by `cos lam`. -/
theorem Ocea.round_trip (self : Ocea ℝ) (lam phi x y : ℝ) (hr : self.rok ≠ 0) (ht : self.rtk ≠ 0)
    (hp : self.sinphi ^ 2 + self.cosphi ^ 2 = 1) (h : |phi| < π / 2) (hl : |lam| < π)
    (hc : cos lam ≠ 0) (ok : Ocea.forward self lam phi = .ok (x, y)) :
    Ocea.inverse self x y = .ok (lam, phi) := by
  have hcp := cos_pos_of_abs h
  have hl' := abs_lt.mp hl
  unfold Ocea.forward at ok
  simp only [num_sin, num_cos, num_tan, num_atan, num_pi, lit0, pure_ok] at ok
  set A := sin phi * self.cosphi + cos phi * self.sinphi * sin lam with hA
  set B := cos phi * cos lam with hB
  set Y := self.sinphi * sin phi - self.cosphi * cos phi * sin lam with hY
  have hB0 : B ≠ 0 := mul_ne_zero hcp.ne' hc
  have e1 : (tan phi * self.cosphi + self.sinphi * sin lam) / cos lam = A / B := by
    rw [tan_eq_sin_div_cos, hA, hB]; field_simp
  have e2 : cos lam < 0 ↔ B < 0 := by
    rw [hB]; constructor
    · intro h; exact mul_neg_of_pos_of_neg hcp h
    · intro h; by_contra hh; exact absurd h (not_lt.mpr (mul_nonneg hcp.le (not_lt.mp hh)))
  obtain ⟨g1, g2⟩ := half_turn_atan (A := A) hB0
  have e3 : A ^ 2 + B ^ 2 = 1 - Y * Y := by
    have s1 := sin_sq_add_cos_sq phi
    have s2 := sin_sq_add_cos_sq lam
    rw [hA, hB, hY]
    linear_combination (sin phi ^ 2 + cos phi ^ 2 * sin lam ^ 2) * hp + s1 + cos phi ^ 2 * s2
  set T := (if B < 0 then arctan (A / B) + π else arctan (A / B)) with hT
  have hx : x = T * self.rtk ∧ y = self.rok * Y := by
    split at ok
    · next h => cases ok; rw [hT, ite_eq_left (e2.mp h), e1]; exact ⟨rfl, rfl⟩
    · next h => cases ok; rw [hT, ite_eq_right (fun hh => h (e2.mpr hh)), e1]; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hx
  unfold Ocea.inverse
  simp only [num_sin, num_cos, num_sqrt, num_asin, num_atan2, lit1, pure_ok]
  rw [mul_div_cancel_left₀ _ hr, mul_div_cancel_right₀ _ ht, ← e3, g1]
  have e4 : Y * self.sinphi + √(A ^ 2 + B ^ 2) * self.cosphi * sin T = sin phi := by
    have : √(A ^ 2 + B ^ 2) * self.cosphi * sin T = self.cosphi * (√(A ^ 2 + B ^ 2) * sin T) := by ring
    rw [this, g2, hA, hY]; linear_combination sin phi * hp
  have e5 : √(A ^ 2 + B ^ 2) * self.sinphi * sin T - Y * self.cosphi = cos phi * sin lam := by
    have : √(A ^ 2 + B ^ 2) * self.sinphi * sin T = self.sinphi * (√(A ^ 2 + B ^ 2) * sin T) := by ring
    rw [this, g2, hA, hY]; linear_combination cos phi * sin lam * hp
  rw [e4, e5, arcsin_sin_abs h.le, hB, arg_polar hcp hl'.1 hl'.2.le]

end ProjModel.Gen.projections.ocea
