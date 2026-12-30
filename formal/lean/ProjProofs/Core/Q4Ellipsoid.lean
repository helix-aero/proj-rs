import ProjProofs.Reals
import ProjModel.Gen.ellipsoid

/-! # The two doors to an ellipsoid -/

namespace ProjModel.Q4Ellipsoid

open Gen.ellipsoid

/-- An ellipsoid made from its axis and its inverse flattening is found again, every number of it, from the axis and the square of the eccentricity it tells. What
it tells hangs together: `1/f` is the number given, `e² = es = f (2 - f)`, and `ra` is the inverse of the axis. -/
theorem q4_two_doors (a rf : ℝ) (e : Ellipsoid ℝ) (h : Ellipsoid.try_new a rf = .ok e) :
    Ellipsoid.try_from_a_es (e.a' (α := ℝ)) (e.es' (α := ℝ)) = .ok e ∧ e.a' (α := ℝ) = a ∧ e.flattening (α := ℝ) * rf = 1 ∧
      e.es' (α := ℝ) = e.flattening (α := ℝ) * (2 - e.flattening (α := ℝ)) ∧ e.e' (α := ℝ) ^ 2 = e.es' (α := ℝ) ∧ 0 < e.e' (α := ℝ) ∧ e.e' (α := ℝ) < 1 ∧
      e.ra' (α := ℝ) * e.a' (α := ℝ) = 1 := by
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold Ellipsoid.try_new at h
  simp only [num_isFinite, not_true_eq_false, or_self, ite_false, zero, one, two] at h
  split at h
  · cases h
  next ha =>
  split at h
  · cases h
  next hr =>
  cases h
  have ha' : 0 < a := not_le.1 ha
  have hr' : 1 < rf := not_le.1 hr
  have f0 : 0 < 1 / rf := by positivity
  have f1 : 1 / rf < 1 := by rw [div_lt_one (by linarith)]; exact hr'
  have s0 : 0 < 1 / rf * (2 - 1 / rf) := mul_pos f0 (by linarith)
  have s1 : 1 / rf * (2 - 1 / rf) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.2 f1)]
  have root : √(1 - 1 / rf * (2 - 1 / rf)) = 1 - 1 / rf := by
    rw [show 1 - 1 / rf * (2 - 1 / rf) = (1 - 1 / rf) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  refine ⟨?_, rfl, ?_, rfl, Real.sq_sqrt s0.le, Real.sqrt_pos.2 s0, ?_, ?_⟩
  · unfold Ellipsoid.try_from_a_es Ellipsoid.a' Ellipsoid.es'
    simp only [num_isFinite, not_true_eq_false, or_self, ite_false, zero, one, ha, s0.le, s1, decide_true, Bool.and_self, num_eq, s0.ne', num_sqrt, root,
      sub_sub_cancel]
    rfl
  · show 1 / rf * rf = 1
    field_simp
  · show √(1 / rf * (2 - 1 / rf)) < 1
    rw [Real.sqrt_lt' one_pos]; linarith
  · show 1 / a * a = 1
    field_simp

end ProjModel.Q4Ellipsoid
