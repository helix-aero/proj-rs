import ProjProofs.LemmasA
import ProjModel.Gen.projections.bipc.s01

/-! # `bipc`: the bipolar conic of the Americas -/

namespace ProjModel.Gen.projections.bipc

open Real ProjModel.LotA

theorem clamp_acos_ok {z : ℝ} (h : |z| ≤ 1) : clamp_acos z = .ok (arccos z) := by
  unfold clamp_acos
  simp only [num_abs, lit1]
  rw [ite_eq_right (not_lt.mpr h)]; rfl

/-- A cosine a rounding past 1 or -1 is read as 1 or -1, and gives the angle 0 or π: at the two poles of the cones the forward
stands. PROJ 9.9.1 answers 1 radian there, thousands of kilometres off. -/
theorem clamp_acos_tol {z : ℝ} (h : |z| ≤ 1.000000001) : clamp_acos z = .ok (arccos z) := by
  by_cases h1 : |z| ≤ 1
  · exact clamp_acos_ok h1
  unfold clamp_acos ONEEPS
  simp only [num_abs, lit1, num_acos]
  rw [ite_eq_left (not_le.mp h1), ite_eq_right (not_lt.mpr h)]
  simp only [pure_ok, Rs.clampF]
  rcases lt_abs.mp (not_le.mp h1) with p | p
  · rw [arccos_of_one_le p.le, ite_eq_right (by linarith), ite_eq_left p, arccos_one]
  · rw [ite_eq_left (by linarith), arccos_neg_one, arccos_of_le_neg_one (by linarith)]

/-- The check keeps the place only if the forward draws it within `1e-7` of the asked point. -/
theorem checked_ok {self : Bipc} {place : Except Gen.engine.TransformError (ℝ × ℝ)} {drawn p : ℝ × ℝ}
    (h : Bipc.checked self place drawn = .ok p) :
    ∃ q, Bipc.forward self p.1 p.2 = .ok q ∧ Num.hypot (q.1 - drawn.1) (q.2 - drawn.2) ≤ SAME_POINT := by
  unfold Bipc.checked at h
  rcases place with e | ⟨lam, phi⟩
  · cases h
  · simp only [bind, Except.bind] at h
    rcases hf : Bipc.forward self lam phi with e | q
    · rw [hf] at h; cases h
    · rw [hf] at h
      simp only at h
      split at h
      · rename_i hc
        cases h
        exact ⟨q, hf, hc⟩
      · cases h

/-- The inverse never answers another place: what it answers is drawn within `1e-7` (the sphere has radius 1) of the point
asked. PROJ 9.9.1 answers places that its own forward refuses. -/
theorem inverse_drawn_there {self : Bipc} {x y : ℝ} {p : ℝ × ℝ} (h : Bipc.inverse self x y = .ok p) :
    ∃ q, Bipc.forward self p.1 p.2 = .ok q ∧ Num.hypot (q.1 - x) (q.2 - y) ≤ SAME_POINT := by
  unfold Bipc.inverse at h
  cases hs : self.noskew
  all_goals
    simp only [hs, Bool.false_eq_true, ite_true, ite_false, bind, Except.bind, pure, Except.pure] at h
    generalize hg : Bipc.checked self (Cone.unroll _ _ _) (x, y) = a at h
    rcases a with e | a
    · exact checked_ok (drawn := (x, y)) h
    · cases h
      exact checked_ok (drawn := (x, y)) hg

end ProjModel.Gen.projections.bipc
