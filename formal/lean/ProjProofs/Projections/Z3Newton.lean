import ProjProofs.LemmasC
import ProjProofs.LemmasA
import ProjModel.Gen.projections.sphere3.s01
import ProjModel.Gen.projections.sphere3.s02

/-! # `sphere3`: where the iteration of Winkel Tripel rests -/

namespace ProjModel.Gen.projections.sphere3

open Real ProjModel.LotA

private theorem first_done {β : Type} (f : ℤ → β → Except Gen.engine.TransformError (ForInStep β)) (s r : β)
    (h : f 0 s = .ok (.done r)) : forIn (Rs.rangeI 0 11) s f = Except.ok r := by
  rw [LotC.rangeI_cons 0 11 (by norm_num), ← Array.forIn_toList]
  simp [List.forIn_cons, h, bind, Except.bind, pure, Except.pure]

/-- The point that Winkel Tripel draws for a place is at rest there: Newton's method started at the place gives it back in one
step, without a refusal. The centre of the map, where the method divides by zero, is left out. -/
theorem z3_wintri_rests (self : Aitoff ℝ) (lam phi x y : ℝ) (hw : self.wintri = true)
    (away : (cos phi * sin (1 / 2 * lam)) ^ 2 + sin phi ^ 2 ≠ 0) (ok : Aitoff.forward self lam phi = .ok (x, y)) :
    wintri_newton self.cosphi1 x y lam phi = .ok (lam, phi) := by
  unfold Aitoff.forward aitoff_forward at ok
  simp only [hw, ite_true, num_sin, num_cos, num_hypot, num_eq, num_atan2, lit0, lit1, lit2, litHalf, pure_ok] at ok
  set S := √((cos phi * sin (1 / 2 * lam)) ^ 2 + sin phi ^ 2) with hS
  set C := cos phi * cos (1 / 2 * lam) with hC
  have hS2 : S ^ 2 = (cos phi * sin (1 / 2 * lam)) ^ 2 + sin phi ^ 2 := sq_sqrt (by positivity)
  have hS0 : 0 < S := lt_of_le_of_ne (sqrt_nonneg _) (fun h => away (by rw [← hS2, ← h]; norm_num))
  have hSC : 1 - C * C = S ^ 2 := by
    rw [hS2, hC]; nlinarith [sin_sq_add_cos_sq phi, sin_sq_add_cos_sq (1 / 2 * lam)]
  have hn : ‖(⟨C, S⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]; linarith
  have harg : Complex.arg ⟨C, S⟩ = arccos C := by
    have := Complex.arg_of_im_nonneg_of_ne_zero (z := ⟨C, S⟩) hS0.le (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
    rw [this, hn, div_one]
  have hpow : (S ^ 2) ^ ((3 : ℝ) / 2) = S ^ 3 := by
    rw [← rpow_natCast, ← rpow_mul hS0.le, ← rpow_natCast]; norm_num
  rw [ite_eq_right (by simpa using hS0.ne'), harg] at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl⟩ := ok
  have half : lam * (1 / 2) = 1 / 2 * lam := by ring
  have f1 : 1 / 2 * (2 * (arccos C / S ^ 3) * S ^ 2 * cos phi * sin (1 / 2 * lam) + lam * self.cosphi1) -
      (2 * cos phi * sin (1 / 2 * lam) * (arccos C / S) + lam * self.cosphi1) * (1 / 2) = 0 := by
    field_simp; ring
  have f2 : 1 / 2 * (arccos C / S ^ 3 * S ^ 2 * sin phi + phi) - (sin phi * (arccos C / S) + phi) * (1 / 2) = 0 := by
    field_simp; ring
  have rem0 : Num.rem (0 : ℝ) Num.pi = 0 := by
    have t : (Num.trunc (0 : ℝ) : ℝ) = 0 := by
      show (if (0 : ℝ) ≤ 0 then ((⌊(0 : ℝ)⌋ : ℤ) : ℝ) else _) = 0
      simp
    show (0 : ℝ) - Real.pi * (Num.trunc (0 / Real.pi) : ℝ) = 0
    rw [zero_div, t, mul_zero, sub_zero]
  have lit32 : (1.5 : ℝ) = 3 / 2 := by norm_num
  have eps : (0 : ℝ) ≤ EPSILON := by unfold EPSILON; norm_num
  unfold wintri_newton
  dsimp only
  rw [first_done _ _ (lam, phi) ?_]
  · rfl
  simp only [num_sin, num_cos, num_acos, num_powf, num_eq, num_abs, lit0, lit1, lit2, lit32, litHalf, half, ← hC, hSC, hpow,
    pow_ne_zero 3 hS0.ne', ite_false, f1, f2, zero_mul, sub_self, zero_div, rem0, abs_zero, sub_zero, eps, and_self, ite_true]
  rfl

end ProjModel.Gen.projections.sphere3
