import ProjProofs.LemmasA
import ProjModel.Gen.projections.bipc.s01

/-! # `bipc`: the bipolar conic of the Americas -/

namespace ProjModel.Gen.projections.bipc

open Real ProjModel.LotA

theorem clamp_acos_ok {z : ℝ} (h : |z| ≤ 1) : clamp_acos z = .ok (arccos z) := by
  unfold clamp_acos
  simp only [num_abs, lit1]
  rw [ite_eq_right (not_lt.mpr h)]; rfl

/-- A cosine a rounding over 1 gives the angle 1 radian, where 0 is meant: at the two poles of the cones the forward is
then off by thousands of kilometres. The source of PROJ does the same. -/
theorem clamp_acos_slip {z : ℝ} (h : 1 < z) (h1 : z ≤ 1.000000001) : clamp_acos z = .ok 1 ∧ arccos z = 0 := by
  constructor
  · unfold clamp_acos ONEEPS
    simp only [num_abs, lit0, lit1, abs_of_pos (zero_lt_one.trans h), pure_ok, throw_error]
    rw [ite_eq_left h, ite_eq_right (not_lt.mpr h1), ite_eq_right (by linarith)]
  · exact arccos_of_one_le h.le

end ProjModel.Gen.projections.bipc
