import ProjProofs.LemmasB
import ProjModel.Gen.projections.generic_inverse.s01

/-! # `generic_inverse`: Newton's method on any forward -/

namespace ProjModel.Gen.projections.generic_inverse

open Real LemmasB

/-- Whatever the forward and the first guess, an answer is a point whose own forward is the one asked for, to the
tolerance: a slow convergence is an error, never a wrong point. -/
theorem generic_inverse_sound (x y lam0 phi0 tol : ℝ) (f : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ))
    (lam phi : ℝ) (ok : generic_inverse_2d x y lam0 phi0 tol f = .ok (lam, phi)) :
    ∃ x' y', f lam phi = .ok (x', y') ∧ |x' - x| < tol ∧ |y' - y| < tol := by
  unfold generic_inverse_2d at ok
  simp only [bind, Except.bind, pure, Except.pure, ← Array.forIn_toList] at ok
  split at ok
  · cases ok
  rename_i s hs
  refine forIn_rule _ (fun _ b => b.1 = none)
    (fun b => ∀ p, b.1 = some p → ∃ x' y', f p.1 p.2 = .ok (x', y') ∧ |x' - x| < tol ∧ |y' - y| < tol)
    ?_ ?_ ?_ _ _ _ rfl hs (lam, phi) ?_
  · intro n a b b' _ h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (simp only [Except.ok.injEq, ForInStep.yield.injEq] at h; rw [← h])
  · intro n a b b' _ h
    split at h
    · cases h
    rename_i v hv
    split at h
    · rename_i hc
      simp only [Except.ok.injEq, ForInStep.done.injEq] at h
      rw [← h]
      intro p hp
      simp only [Option.some.injEq] at hp
      rw [← hp]
      exact ⟨v.1, v.2, hv, hc.1, hc.2⟩
    repeat' split at h
    all_goals (cases h; done)
  · intro b hb p hp
    rw [hb] at hp
    cases hp
  · split at ok
    · rename_i r hr
      simp only [Except.ok.injEq] at ok
      rw [hr, ok]
    · cases ok

end ProjModel.Gen.projections.generic_inverse
