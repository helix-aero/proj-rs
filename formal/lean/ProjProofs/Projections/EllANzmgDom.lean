import ProjProofs.LemmasB
import ProjProofs.Core.Frame
import ProjModel.Gen.projections.nzmg.s01

/-! # `nzmg`: the refused geographic coordinates -/

namespace ProjModel.Gen.projections.nzmg

open Real LemmasB

/-- Refused exactly: a latitude more than `1e-12` radian beyond a pole, the north one or the south one, or a longitude beyond 10 radians. -/
theorem geographic_refused (frame : Gen.engine.Frame ℝ) (lon lat lam0 : ℝ) :
    geographic frame lon lat lam0 = .error Gen.engine.TransformError.InvalidCoord ↔
      π / 2 + 1e-12 < |lat| ∨ 10 < |lon| := by
  have h4 := pi_lt_d2
  have pi10 : (10 : ℝ) < |lon| → π < |lon| := fun h => by
    have : π < 10 := by norm_num at h4; linarith
    linarith
  have lonh : (|lon| > π ∧ |lon| > 10) ↔ 10 < |lon| := ⟨fun h => h.2, fun h => ⟨pi10 h, h⟩⟩
  unfold geographic
  num_goal
  simp only [not_true_eq_false, or_self, ite_false, show (10.0 : ℝ) = 10 by norm_num, lonh]
  rcases Gen.engine.latitude_gate_cases lat with ⟨h, e⟩ | ⟨h, p, e, -⟩
  · rw [e]; exact iff_of_true rfl (Or.inl h)
  · rw [e]
    simp only [not_lt.2 h, false_or, bind, Except.bind, pure, Except.pure]
    by_cases hlon : 10 < |lon|
    · simp [hlon]
    · rw [if_neg hlon]
      refine iff_of_false (fun c => ?_) hlon
      repeat' split at c
      all_goals first | contradiction | cases c

end ProjModel.Gen.projections.nzmg
