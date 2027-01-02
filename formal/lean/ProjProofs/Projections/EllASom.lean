import ProjProofs.LemmasB
import ProjModel.Gen.projections.som.s02

/-! # `som`: the Landsat and MISR orbits that `build` accepts -/

namespace ProjModel.Gen.projections.som

open Real LemmasB

/-- `+proj=misrsom +path=p`: accepted exactly for `p` in `1..233`; the orbit then has inclination `98.30382°`, a period
of `98.88` minutes and its ascending node `p` steps of `1/233` turn west of `129.3056°`. -/
theorem build_misrsom (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (v : Option ℤ)
    (hv : Gen.engine.Params.integer (α := ℝ) params "path" = .ok v) :
    build "misrsom" params frame =
      if 1 ≤ v.getD 0 ∧ v.getD 0 ≤ 233 then
        .ok (some (Gen.engine.classic_step
          { frame with lam0 := DEG * 129.3056 - TWOPI / 233 * (v.getD 0 : ℝ) }
          (Som.toKernel (Som.new (98.30382 * DEG) (98.88 / 1440) 0 frame))))
      else .error (Gen.engine.CreateError.IllegalValue "path") := by
  unfold build
  simp only [hv, bind, Except.bind, pure, Except.pure]
  by_cases h : 1 ≤ v.getD 0 ∧ v.getD 0 ≤ 233
  · rw [if_pos h]
    simp only [h.1, h.2, decide_true, Bool.and_self, not_true_eq_false, ite_false]
    num_goal
    simp only [show (233.0 : ℝ) = 233 by norm_num, show (0.0 : ℝ) = 0 by norm_num, show (1440.0 : ℝ) = 1440 by norm_num]
  · rw [if_neg h]
    have : ¬ ((decide (1 ≤ v.getD 0) && decide (v.getD 0 ≤ 233)) = true) := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
    simp only [if_pos this]
    rfl

/-- `+proj=lsat +lsat=s +path=p`: refused unless `s` is one of the five satellites and `p` one of its paths, `1..251` for
the first three and `1..233` for the last two. -/
theorem build_lsat_accepts (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (s p : Option ℤ)
    (hs : Gen.engine.Params.integer (α := ℝ) params "lsat" = .ok s)
    (hp : Gen.engine.Params.integer (α := ℝ) params "path" = .ok p)
    (step : Gen.engine.Step ℝ) (ok : build "lsat" params frame = .ok (some step)) :
    1 ≤ s.getD 0 ∧ s.getD 0 ≤ 5 ∧ 1 ≤ p.getD 0 ∧ p.getD 0 ≤ (if s.getD 0 ≤ 3 then 251 else 233) := by
  unfold build at ok
  simp only [hs, hp, bind, Except.bind, pure, Except.pure] at ok
  by_cases h : (decide (1 ≤ s.getD 0) && decide (s.getD 0 ≤ 5)) = true
  swap
  · simp only [if_pos h] at ok; cases ok
  simp only [if_neg (not_not.mpr h)] at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases h' : p.getD 0 ≤ 0 ∨ p.getD 0 > (if s.getD 0 ≤ 3 then 251 else 233)
  · simp only [if_pos h'] at ok; cases ok
  · push Not at h'
    exact ⟨h.1, h.2, by omega, h'.2⟩

/-- A value is kept by `require_range` exactly when it is in the closed interval. -/
theorem require_range_iff (value lo hi : ℝ) (name : String) :
    require_range value lo hi name = .ok value ↔ lo ≤ value ∧ value ≤ hi := by
  unfold require_range
  num_goal
  split
  · rename_i h
    refine ⟨fun c => (by cases c), fun ⟨a, b⟩ => ?_⟩
    rcases h with h | h <;> linarith
  · rename_i h
    push Not at h
    exact ⟨fun _ => h, fun _ => rfl⟩

end ProjModel.Gen.projections.som
