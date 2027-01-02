import ProjProofs.LemmasA
import ProjModel.Gen.projections.guyou.s01

/-! # `guyou` -/

namespace ProjModel.Gen.projections.guyou

open Real ProjModel.LotA

theorem ell_int_5_odd (t : ℝ) : ell_int_5 (-t) = -ell_int_5 t := by
  unfold ell_int_5
  simp only [neg_mul, mul_neg, neg_neg]
  rfl

theorem Guyou.refuses (self : Guyou) (lam phi : ℝ) (h : π / 2 + 1.0e-9 < |lam|) :
    Guyou.forward self lam phi = .error .OutsideDomain := by
  unfold Guyou.forward TOL
  simp only [num_abs, fracPi2_real]
  rw [ite_eq_left (by linarith)]; rfl

theorem Guyou.north_pole (self : Guyou) (lam : ℝ) (h : |lam| ≤ π / 2) :
    Guyou.forward self lam (π / 2) = .ok (0, 1.85407) := by
  have := pi_pos
  unfold Guyou.forward TOL POLE_Y
  simp only [num_abs, fracPi2_real, lit0]
  rw [ite_eq_right (by norm_num; linarith), abs_of_pos (show 0 < π / 2 by linarith), sub_self, abs_zero, ite_eq_left (by norm_num),
    ite_eq_right (by linarith)]
  rfl

end ProjModel.Gen.projections.guyou
