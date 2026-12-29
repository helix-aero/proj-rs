import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.ob_tran.s03

/-! # `ob_tran`: the transverse rotation is undone by its inverse -/

namespace ProjModel.Gen.projections.ob_tran

open Real LemmasB

set_option linter.all false

/-- Within the closed unit interval the arcsine of `ob_tran` is the arcsine. -/
theorem asin_checked_unit (v : ℝ) (h : |v| ≤ 1) : asin_checked v = .ok (arcsin v) := by
  have tol : ¬ (1.00000000000001 : ℝ) < |v| := not_lt.2 (le_trans h (by norm_num))
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold asin_checked ONE_TOL
  num_goal
  by_cases h1 : (1 : ℝ) ≤ |v|
  · have e : |v| = 1 := le_antisymm h h1
    rw [if_pos h1, if_neg tol]
    rcases (abs_eq zero_le_one).1 e with rfl | rfl
    · rw [if_neg (by norm_num), arcsin_one]
    · rw [if_pos (by norm_num), arcsin_neg_one]
  · rw [if_neg h1]

/-- Rotating by the transverse pole and then by its inverse gives the point back, away from the poles of both frames
(the threshold of `atan2_small`). -/
theorem rotate_transverse_round_trip (self : ObTran ℝ) (lam phi : ℝ) (hphi : |phi| < π / 2)
    (h1 : -π < lam) (h2 : lam ≤ π)
    (far : ¬ (|cos phi * sin lam| < 1e-50 ∧ |sin phi| < 1e-50))
    (far' : ¬ (|cos phi * sin lam| < 1e-50 ∧ |cos phi * cos lam| < 1e-50)) :
    (ObTran.rotate_transverse self lam phi false >>= fun p => ObTran.rotate_transverse self p.1 p.2 true) =
      .ok (lam, phi) := by
  have hc : 0 < cos phi := cos_pos_of_mem_Ioo ⟨(abs_lt.1 hphi).1, (abs_lt.1 hphi).2⟩
  have small : ∀ y x : ℝ, ¬ (|y| < 1e-50 ∧ |x| < 1e-50) → atan2_small y x = Complex.arg ⟨x, y⟩ := by
    intro y x h
    unfold atan2_small
    num_goal
    have e : (10e-51 : ℝ) = 1e-50 := by norm_num
    rw [e, if_neg h]
  set z : ℂ := ⟨sin phi, cos phi * sin lam⟩ with hz
  have z0 : z ≠ 0 := by
    intro k
    have a : sin phi = 0 := congrArg Complex.re k
    have b : cos phi * sin lam = 0 := congrArg Complex.im k
    exact far (by rw [a, b]; norm_num)
  set r := ‖z‖ with hr
  have r0 : 0 < r := norm_pos_iff.2 z0
  have rc : r * cos z.arg = sin phi := Complex.norm_mul_cos_arg z
  have rs : r * sin z.arg = cos phi * sin lam := Complex.norm_mul_sin_arg z
  have r2 : r ^ 2 = sin phi ^ 2 + (cos phi * sin lam) ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]; simp only [hz]; ring
  set v := (-cos phi) * cos lam with hv
  have id1 : r ^ 2 + v ^ 2 = 1 := by
    rw [r2, hv]
    linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi
  have hv1 : |v| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg r])
  have cp : cos (arcsin v) = r := by
    rw [cos_arcsin, show 1 - v ^ 2 = r ^ 2 by linarith, sqrt_sq r0.le]
  have sp : sin (arcsin v) = v := sin_arcsin (abs_le.1 hv1).1 (abs_le.1 hv1).2
  have fwd : ObTran.rotate_transverse self lam phi false =
      .ok (Gen.angle.adjlon (z.arg + self.lamp), arcsin v) := by
    unfold ObTran.rotate_transverse
    num_goal
    rw [small _ _ far, ← hz, ← hv, asin_checked_unit v hv1]
  rw [fwd]
  show ObTran.rotate_transverse self (Gen.angle.adjlon (z.arg + self.lamp)) (arcsin v) true = .ok (lam, phi)
  have ss : sin (Gen.angle.adjlon (z.arg + self.lamp) - self.lamp) = sin z.arg ∧
      cos (Gen.angle.adjlon (z.arg + self.lamp) - self.lamp) = cos z.arg := by
    obtain ⟨k, hk⟩ := Gen.angle.adjlon_congr (z.arg + self.lamp)
    have e : Gen.angle.adjlon (z.arg + self.lamp) - self.lamp = z.arg - k * (2 * π) := by rw [hk]; ring
    rw [e, sin_sub_int_mul_two_pi, cos_sub_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  have a1 : cos (arcsin v) * sin (Gen.angle.adjlon (z.arg + self.lamp) - self.lamp) = cos phi * sin lam := by
    rw [cp, ss.1, rs]
  have a2 : -sin (arcsin v) = cos phi * cos lam := by rw [sp, hv]; ring
  have a3 : cos (arcsin v) * cos (Gen.angle.adjlon (z.arg + self.lamp) - self.lamp) = sin phi := by
    rw [cp, ss.2, rc]
  unfold ObTran.rotate_transverse
  num_goal
  rw [a1, a2, a3, small _ _ far', LotA.arg_polar hc h1 h2,
    asin_checked_unit _ (abs_sin_le_one phi), arcsin_sin (abs_lt.1 hphi).1.le (abs_lt.1 hphi).2.le]

end ProjModel.Gen.projections.ob_tran
