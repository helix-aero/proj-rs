import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s13

/-! # `defmodel`: the step over the evaluator, and the extent in the evaluator's units -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.defmodel

open LotC

/-- The inverse step refuses, as outside the domain, exactly when `evaluate_inverse` gives nothing. -/
theorem Model.inverse_refuses (self : Model ℝ) (c : Gen.engine.Coord ℝ) (e : Gen.engine.TransformError) :
    self.inverse c = .error e ↔
      e = .OutsideDomain ∧ self.evaluator.evaluate_inverse c.x c.y c.z c.t = none := by
  unfold Model.inverse
  cases h : self.evaluator.evaluate_inverse c.x c.y c.z c.t <;>
    simp [h, Rs.okOr, bind, Except.bind, pure, Except.pure, eq_comm]

/-- The inverse step returns the three numbers of `evaluate_inverse`, with the time unchanged. -/
theorem Model.inverse_answers (self : Model ℝ) (c q : Gen.engine.Coord ℝ) (h : self.inverse c = .ok q) :
    q.t = c.t ∧ ∃ a, self.evaluator.evaluate_inverse c.x c.y c.z c.t = some a ∧
      q.x = Rs.idx a 0 ∧ q.y = Rs.idx a 1 ∧ q.z = Rs.idx a 2 := by
  unfold Model.inverse at h
  cases ha : self.evaluator.evaluate_inverse c.x c.y c.z c.t with
  | none => simp [ha, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
  | some a =>
    simp only [ha, Rs.okOr, bind, Except.bind, pure, Except.pure, num_isFinite, not_true, ite_false,
      Except.ok.injEq] at h
    subst h
    exact ⟨rfl, a, rfl, rfl, rfl, rfl⟩

/-- A geographic extent, written in degrees, keeps its order in radians; a projected one is not changed. -/
theorem normalized_spec (e : SpatialExtent ℝ) (hx : e.minx ≤ e.maxx) (hy : e.miny ≤ e.maxy) (g : Bool) :
    (e.normalized g).minx ≤ (e.normalized g).maxx ∧ (e.normalized g).miny ≤ (e.normalized g).maxy ∧
    (e.normalized true).minx = e.minx * Real.pi / 180 ∧ (e.normalized true).maxx = e.maxx * Real.pi / 180 ∧
    (e.normalized false).minx = e.minx ∧ (e.normalized false).maxx = e.maxx := by
  have d : (DEG_TO_RAD : ℝ) = Real.pi / 180 := by
    show Real.pi / (180.0 : ℝ) = Real.pi / 180
    norm_num
  have p : (0 : ℝ) ≤ Real.pi / 180 := by positivity
  have one : (1.0 : ℝ) = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases g <;> simp only [SpatialExtent.normalized, Bool.false_eq_true, ite_false, ite_true, num_mul, d, one, mul_one]
    · exact hx
    · exact mul_le_mul_of_nonneg_right hx p
  · cases g <;> simp only [SpatialExtent.normalized, Bool.false_eq_true, ite_false, ite_true, num_mul, d, one, mul_one]
    · exact hy
    · exact mul_le_mul_of_nonneg_right hy p
  all_goals simp only [SpatialExtent.normalized, Bool.false_eq_true, ite_false, ite_true, num_mul, d, one, mul_one,
    mul_div_assoc]

end ProjModel.Gen.projections.models.defmodel
