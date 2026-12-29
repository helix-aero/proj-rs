import ProjProofs.LemmasB
import ProjModel.Gen.projections.nzmg.s01

/-! # `nzmg`: the refused geographic coordinates -/

namespace ProjModel.Gen.projections.nzmg

open Real LemmasB

/-- Refused exactly: a latitude more than `1e-12` over `π/2`, any latitude under `-π/2` (the tolerance does not apply
on that side, as in PROJ 9.9.1), or a longitude beyond 10 radians. -/
theorem geographic_refused (frame : Gen.engine.Frame ℝ) (lon lat lam0 : ℝ) :
    geographic frame lon lat lam0 = .error Gen.engine.TransformError.InvalidCoord ↔
      1e-12 < lat - π / 2 ∨ lat < -(π / 2) ∨ 10 < |lon| := by
  have hp := pi_pos
  have h4 := pi_lt_d2
  have pi10 : (10 : ℝ) < |lon| → π < |lon| := fun h => by
    have : π < 10 := by norm_num at h4; linarith
    linarith
  have lonh : (|lon| > π ∧ |lon| > 10) ↔ 10 < |lon| := ⟨fun h => h.2, fun h => ⟨pi10 h, h⟩⟩
  have big : (0 : ℝ) < 1e-12 := by norm_num
  unfold geographic
  num_goal
  simp only [not_true_eq_false, or_self, ite_false, fracPi2_real, EPS_LAT, show (1.0e-12 : ℝ) = 1e-12 by norm_num,
    show (0.0 : ℝ) = 0 by norm_num, show (10.0 : ℝ) = 10 by norm_num, lonh, bind, Except.bind, pure, Except.pure]
  by_cases hlat : |lat| > π / 2
  swap
  · obtain ⟨l, u⟩ := abs_le.mp (not_lt.mp hlat)
    have a : ¬ 1e-12 < lat - π / 2 := by linarith
    have b : ¬ lat < -(π / 2) := not_lt.mpr l
    simp only [if_neg hlat, a, b, false_or]
    by_cases hlon : 10 < |lon|
    · simp [hlon]
    · rw [if_neg hlon]
      refine iff_of_false (fun c => ?_) hlon
      repeat' split at c
      all_goals first | contradiction | cases c
  · simp only [if_pos hlat]
    by_cases hs : lat > 0
    · have hgt : π / 2 < lat := by rwa [abs_of_pos hs] at hlat
      have b : ¬ lat < -(π / 2) := by linarith
      simp only [if_pos hs, b, false_or]
      by_cases hbig : lat - π / 2 > 1e-12
      · simp [hbig]
      · have a : ¬ 1e-12 < lat - π / 2 := hbig
        simp only [if_neg hbig, a, false_or]
        by_cases hlon : 10 < |lon|
        · simp [hlon]
        · rw [if_neg hlon]
          refine iff_of_false (fun c => ?_) hlon
          repeat' split at c
          all_goals first | contradiction | cases c
    · have hneg : lat < -(π / 2) := by
        rw [abs_of_nonpos (not_lt.mp hs)] at hlat; linarith
      have low : lat - π / 2 < -1e-12 := by
        have : (1e-12 : ℝ) < 1 := by norm_num
        have := pi_gt_three
        linarith
      simp [hs, low, hneg]

end ProjModel.Gen.projections.nzmg
