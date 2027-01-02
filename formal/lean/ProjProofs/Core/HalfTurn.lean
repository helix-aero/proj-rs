import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.projmath

/-! # `half_turn`: a longitude read on the edge of a map -/

namespace ProjModel.Gen.projmath

open Real

theorem half_turn_ok {lam : ℝ} (h : |lam| ≤ π) : half_turn lam = .ok lam := by
  unfold half_turn
  num_goal
  rw [ite_eq_left (by linarith [show (0 : ℝ) ≤ 1.0e-9 by norm_num]), LotA.clampF_eq h]

/-- An answer is a longitude of the map, and it is the one asked or its edge, `1e-9` radian away at most. -/
theorem half_turn_spec {lam l : ℝ} (ok : half_turn lam = .ok l) : |l| ≤ π ∧ |l - lam| ≤ 1.0e-9 := by
  unfold half_turn at ok
  num_at ok
  split at ok
  · next h =>
    cases ok
    refine ⟨LotA.abs_clampF_le _ pi_pos.le, ?_⟩
    by_cases hl : |lam| ≤ π
    · rw [LotA.clampF_eq hl, sub_self, abs_zero]; norm_num
    · unfold Rs.clampF
      have hp := pi_pos
      num_goal
      rcases lt_abs.mp (not_le.mp hl) with h1 | h1
      · rw [abs_of_pos (by linarith)] at h
        simp only [show ¬ lam < -π by linarith, h1, if_true, if_false]
        rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)] at h
        simp only [show lam < -π by linarith, if_true]
        rw [abs_of_pos (by linarith)]; linarith
  · cases ok

/-- The same where a projection reads it, with its own error. -/
theorem of_half_turn {ε : Type} {f : Unit → ε} {lam l : ℝ} (ok : Except.mapError f (half_turn lam) = .ok l) :
    |l| ≤ π ∧ |l - lam| ≤ 1.0e-9 := by
  cases h : half_turn lam with
  | error e => rw [h] at ok; cases ok
  | ok v => rw [h] at ok; cases ok; exact half_turn_spec h

end ProjModel.Gen.projmath
