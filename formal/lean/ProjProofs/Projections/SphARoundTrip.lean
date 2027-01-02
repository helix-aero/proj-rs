import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.projections.misc.s02
import ProjModel.Gen.projections.sphere2.s02

/-! # `putp2` and `mbt_fps`: the inverse of a forward, in terms of the Newton residual -/

namespace ProjModel.Gen.projections.misc

open Real ProjModel.LotA

/-- Whatever latitude `q` the Newton iteration of the forward stopped at (or its `±π/3` fallback): the inverse gives the
longitude back exactly, and its latitude has the sine of `phi` plus the residual of the equation at `q` over `C_P`. -/
theorem Putp2.round_trip_residual (self : Putp2) (lam phi x y : ℝ) (ok : Putp2.forward self lam phi = .ok (x, y)) :
    ∃ q, x = 1.89490 * lam * (cos q - 1 / 2) ∧ y = 1.71848 * sin q ∧
      (|q| ≤ π / 2 → cos q ≠ 1 / 2 →
        |sin phi + (q + sin q * (cos q - 1) - 0.6141848493043784 * sin phi) / 0.6141848493043784| ≤ 1 →
        Putp2.inverse self x y = .ok (lam, arcsin (sin phi +
          (q + sin q * (cos q - 1) - 0.6141848493043784 * sin phi) / 0.6141848493043784))) := by
  unfold Putp2.forward at ok
  simp only [pure_ok] at ok
  obtain ⟨s, -, ok⟩ := ProjModel.LotC.bind_eq_ok ok
  have : ∃ q, x = 1.89490 * lam * (cos q - 1 / 2) ∧ y = 1.71848 * sin q := by
    split at ok <;>
      (injection ok with ok; injection ok with e1 e2
       refine ⟨_, ?_, e2.symm⟩
       rw [← e1, litHalf]; rfl)
  obtain ⟨q, hx, hy⟩ := this
  refine ⟨q, hx, hy, fun hq hc hb => ?_⟩
  have cy : (1.71848 : ℝ) ≠ 0 := by norm_num
  have e1 : y / 1.71848 = sin q := by rw [hy]; field_simp
  have asq : asin_or (sin q) = .ok q := by
    have b := abs_le.mp hq
    unfold asin_or
    rw [aasin_of_le_one (abs_sin_le_one _), arcsin_sin b.1 b.2]; rfl
  have e2 : x / (1.89490 * (cos q - 0.5)) = lam := by
    have a : cos q - 1 / 2 ≠ 0 := sub_ne_zero.mpr hc
    have b : (1.89490 : ℝ) ≠ 0 := by norm_num
    have d : (1.89490 : ℝ) * (cos q - 1 / 2) ≠ 0 := mul_ne_zero b a
    rw [hx, litHalf, div_eq_iff d]; ring
  have e3 : (q + sin q * (cos q - 1.0)) / 0.6141848493043784 =
      sin phi + (q + sin q * (cos q - 1) - 0.6141848493043784 * sin phi) / 0.6141848493043784 := by
    have : (0.6141848493043784 : ℝ) ≠ 0 := by norm_num
    rw [lit1]; field_simp; ring
  unfold Putp2.inverse
  simp only [num_cos, num_sin, e1, asq, ok_bind, e2, e3]
  unfold asin_or
  rw [aasin_of_le_one hb]; rfl

end ProjModel.Gen.projections.misc

namespace ProjModel.Gen.projections.sphere2

open Real ProjModel.LotA

/-- The same for `mbt_fps`, where `t = q / C2` is the angle the forward prints. -/
theorem MbtFps.round_trip_residual (self : MbtFps) (lam phi x y : ℝ) (ok : MbtFps.forward self lam phi = .ok (x, y)) :
    ∃ q, x = 0.22248 * lam * (1 + 3 * cos q / cos (q / 1.36509)) ∧ y = 1.44492 * sin (q / 1.36509) ∧
      (|q / 1.36509| ≤ π / 2 → 1 + 3 * cos q / cos (q / 1.36509) ≠ 0 →
        |sin phi + (0.45503 * sin (q / 1.36509) + sin q - 1.41546 * sin phi) / 1.41546| ≤ 1 →
        MbtFps.inverse self x y = .ok (lam, arcsin (sin phi +
          (0.45503 * sin (q / 1.36509) + sin q - 1.41546 * sin phi) / 1.41546))) := by
  unfold MbtFps.forward at ok
  simp only [pure_ok] at ok
  obtain ⟨s, -, ok⟩ := ProjModel.LotC.bind_eq_ok ok
  split at ok
  · cases ok
  have : ∃ q, x = 0.22248 * lam * (1 + 3 * cos q / cos (q / 1.36509)) ∧ y = 1.44492 * sin (q / 1.36509) := by
    injection ok with ok
    injection ok with e1 e2
    refine ⟨_, ?_, e2.symm⟩
    rw [← e1, show (1 : ℝ) = 1.0 by norm_num, show (3 : ℝ) = 3.0 by norm_num]; rfl
  obtain ⟨q, hx, hy⟩ := this
  refine ⟨q, hx, hy, fun hq hc hb => ?_⟩
  set t := q / 1.36509 with ht
  have e1 : y / 1.44492 = sin t := by
    have : (1.44492 : ℝ) ≠ 0 := by norm_num
    rw [hy]; field_simp
  have asq : asin_or (sin t) = .ok t := by
    have b := abs_le.mp hq
    unfold asin_or
    rw [aasin_of_le_one (abs_sin_le_one _), arcsin_sin b.1 b.2]; rfl
  have eq : 1.36509 * t = q := by
    have : (1.36509 : ℝ) ≠ 0 := by norm_num
    rw [ht]; field_simp
  have e2 : x / (0.22248 * (1.0 + 3.0 * cos q / cos t)) = lam := by
    have : (0.22248 : ℝ) ≠ 0 := by norm_num
    rw [hx, show (1.0 : ℝ) = 1 by norm_num, show (3.0 : ℝ) = 3 by norm_num, div_eq_iff (mul_ne_zero this hc)]; ring
  have e3 : (0.45503 * sin t + sin q) / 1.41546 =
      sin phi + (0.45503 * sin t + sin q - 1.41546 * sin phi) / 1.41546 := by
    have : (1.41546 : ℝ) ≠ 0 := by norm_num
    field_simp; ring
  unfold MbtFps.inverse
  simp only [num_cos, num_sin, e1, asq, ok_bind, eq, e2, e3]
  unfold asin_or
  rw [aasin_of_le_one hb]; rfl

end ProjModel.Gen.projections.sphere2
