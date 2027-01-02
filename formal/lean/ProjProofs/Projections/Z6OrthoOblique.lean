import ProjProofs.Projections.PaOrthoEll

/-!
# `ortho` on an ellipsoid, oblique aspect: the inverse is exact

Dividing the polar axis by `√(1 - es)` turns the ellipsoid into the sphere of radius 1; the eye at infinity stays at infinity. The inverse turns that sphere.
-/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace ProjModel.Gen.projections.ortho

open Real PaOrthoEll

/-- The place of the unit sphere, seen from the front: `p` and `u` are found again from the height `v` on the plane and the rest `1 - x² - v²`. -/
private theorem turned_back {x p u c s : ℝ} (one : x ^ 2 + p ^ 2 + u ^ 2 = 1) (cs : s ^ 2 + c ^ 2 = 1) (front : 0 ≤ p * c + u * s) :
    1 - x * x - (u * c - p * s) * (u * c - p * s) = (p * c + u * s) ^ 2 ∧
      √(1 - x * x - (u * c - p * s) * (u * c - p * s)) * c - (u * c - p * s) * s = p ∧
      √(1 - x * x - (u * c - p * s) * (u * c - p * s)) * s + (u * c - p * s) * c = u := by
  have e : 1 - x * x - (u * c - p * s) * (u * c - p * s) = (p * c + u * s) ^ 2 := by
    linear_combination (-1) * one - (p ^ 2 + u ^ 2) * cs
  refine ⟨e, ?_, ?_⟩
  · rw [e, sqrt_sq front]; linear_combination p * cs
  · rw [e, sqrt_sq front]; linear_combination u * cs

/-- Oblique aspect of an ellipsoid, any `+alpha` and `+k_0`: every place of the half that is seen, its edge included, comes back exactly. At a pole the
latitude does, and the longitude is 0. -/
theorem Ortho.z6_oblique_round_trip (o : Ortho ℝ) (h : o.PaEll) (hm : o.mode = .Oblique) (one : o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1)
    (scale : o.y_scale = √(1 - o.es * o.cosph0 * o.cosph0)) (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hp : |phi| ≤ π / 2)
    (see : 0 ≤ o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam) (ok : Ortho.forward o lam phi = .ok (x, y)) :
    Ortho.inverse o x y = .ok (if |phi| < π / 2 then lam else 0, phi) := by
  obtain ⟨hn, hnn, hd⟩ := normal h.es0 h.es1 phi
  have hp' := abs_le.mp hp
  have hcos : 0 ≤ cos phi := cos_nonneg_of_mem_Icc ⟨hp'.1, hp'.2⟩
  have hes0 : 0 < 1 - o.es := by linarith [h.es1]
  unfold Ortho.forward at ok
  simp only [h.ellips] at ok
  pa_ell at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  unfold Ortho.inverse
  simp only [h.ellips, hm, h.one_es]
  pa_ell
  rw [show x = (x, y).1 from rfl, show y = (x, y).2 from rfl, ← ok, o.pa_unrotate h.k0 h.alpha]
  simp only [scale, h.shift]
  generalize 1 / √(1 - o.es * sin phi * sin phi) = N at *
  generalize o.sinph0 = s at *
  generalize o.cosph0 = c at *
  have hq : 0 < 1 - o.es * c * c := by nlinarith [sq_nonneg s, sq_nonneg c, h.es0]
  obtain ⟨W, hW, W0⟩ : ∃ W, W = √(1 - o.es * c * c) ∧ 0 < W := ⟨_, rfl, sqrt_pos.mpr hq⟩
  obtain ⟨b, hb, b0⟩ : ∃ b, b = √(1 - o.es) ∧ 0 < b := ⟨_, rfl, sqrt_pos.mpr hes0⟩
  have W2 : W ^ 2 = 1 - o.es * c * c := by rw [hW, sq_sqrt hq.le]
  have b2 : b ^ 2 = 1 - o.es := by rw [hb, sq_sqrt hes0.le]
  rw [← hW, ← hb]
  have drawn : (N * (sin phi * c - cos phi * s * cos lam) + o.es * (o.nu0 * s - N * sin phi) * c - o.es * o.nu0 * s * c) / W =
      N * b * sin phi * (c * b / W) - N * cos phi * cos lam * (s / W) := by
    field_simp
    linear_combination (-(N * sin phi * c)) * b2
  have sphere : (N * cos phi * sin lam) ^ 2 + (N * cos phi * cos lam) ^ 2 + (N * b * sin phi) ^ 2 = 1 := by
    linear_combination hnn + N ^ 2 * sin phi ^ 2 * b2 + N ^ 2 * cos phi ^ 2 * sin_sq_add_cos_sq lam + N ^ 2 * sin_sq_add_cos_sq phi
  have unit : (s / W) ^ 2 + (c * b / W) ^ 2 = 1 := by
    field_simp
    linear_combination c ^ 2 * b2 - W2 + one
  have front : 0 ≤ N * cos phi * cos lam * (c * b / W) + N * b * sin phi * (s / W) := by
    rw [show N * cos phi * cos lam * (c * b / W) + N * b * sin phi * (s / W) = N * b / W * (s * sin phi + c * cos phi * cos lam) by ring]
    exact mul_nonneg (by positivity) see
  obtain ⟨rest, across, axial⟩ := turned_back sphere unit front
  rw [drawn]
  have pos : ¬ 1 - N * cos phi * sin lam * (N * cos phi * sin lam) -
      (N * b * sin phi * (c * b / W) - N * cos phi * cos lam * (s / W)) * (N * b * sin phi * (c * b / W) - N * cos phi * cos lam * (s / W)) <
        -1.0e-11 := by
    rw [rest, not_lt]
    exact le_trans (by norm_num) (sq_nonneg _)
  have top : max (1 - N * cos phi * sin lam * (N * cos phi * sin lam) -
      (N * b * sin phi * (c * b / W) - N * cos phi * cos lam * (s / W)) * (N * b * sin phi * (c * b / W) - N * cos phi * cos lam * (s / W))) 0 =
        1 - N * cos phi * sin lam * (N * cos phi * sin lam) -
      (N * b * sin phi * (c * b / W) - N * cos phi * cos lam * (s / W)) * (N * b * sin phi * (c * b / W) - N * cos phi * cos lam * (s / W)) :=
    max_eq_left (by rw [rest]; positivity)
  simp only [if_neg pos, num_max, top, across, axial]
  have N0 : 0 ≤ N * cos phi := mul_nonneg hn.le hcos
  have flat : √((N * cos phi * sin lam) ^ 2 + (N * cos phi * cos lam) ^ 2) = N * cos phi := by
    rw [show (N * cos phi * sin lam) ^ 2 + (N * cos phi * cos lam) ^ 2 = (N * cos phi) ^ 2 by
      linear_combination (N * cos phi) ^ 2 * sin_sq_add_cos_sq lam, sqrt_sq N0]
  have lat : Complex.arg ⟨b * (N * cos phi), N * b * sin phi⟩ = phi :=
    arg_of (r := N * b) (by positivity) (by ring) (by ring) (by linarith [pi_pos]) (by linarith [pi_pos])
  have lon : Complex.arg ⟨N * cos phi * cos lam, N * cos phi * sin lam⟩ = if |phi| < π / 2 then lam else 0 := by
    split
    · rename_i hl
      obtain ⟨l1, l2⟩ := abs_lt.mp hl
      exact arg_of (mul_pos hn (cos_pos_of_mem_Ioo ⟨l1, l2⟩)) (by ring) (by ring) h1 h2
    · rename_i hl
      have at_pole : cos phi = 0 := by rw [← cos_abs, le_antisymm hp (not_lt.mp hl), cos_pi_div_two]
      rw [at_pole]
      simp only [mul_zero, zero_mul]
      exact Complex.arg_zero
  rw [flat, lat, lon]

end ProjModel.Gen.projections.ortho
