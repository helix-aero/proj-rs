import ProjProofs.LemmasB
import ProjModel.Gen.projections.imw_p.s02

/-! # `imw_p`: the standard parallels that `build` refuses and keeps -/

namespace ProjModel.Gen.projections.imw_p

open Real LemmasB

/-- `+proj=imw_p`: standard parallels that are equal, or symmetric about the equator, to `2e-10` radian are refused. -/
theorem build_refuses (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (a b : Option ℝ)
    (f1 : Gen.engine.Params.flag (α := ℝ) params "lat_1" = true)
    (f2 : Gen.engine.Params.flag (α := ℝ) params "lat_2" = true)
    (h1 : Gen.engine.Params.radians params "lat_1" = .ok a)
    (h2 : Gen.engine.Params.radians params "lat_2" = .ok b)
    (bad : |1 / 2 * (b.getD 0 - a.getD 0)| < 1e-10 ∨ |1 / 2 * (b.getD 0 + a.getD 0)| < 1e-10) :
    build "imw_p" params frame = .error (Gen.engine.CreateError.IllegalValue "lat_1") := by
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, f1, f2, or_self, h1, h2, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [EPS, show (1.0e-10 : ℝ) = 1e-10 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num,
    show (0.0 : ℝ) = 0 by norm_num, if_pos bad]

/-- Whatever `build` accepts, `lat_1` and `lat_2` were both given. -/
theorem build_needs_both (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (ok : build "imw_p" params frame = .ok (some step)) :
    Gen.engine.Params.flag (α := ℝ) params "lat_1" = true ∧ Gen.engine.Params.flag (α := ℝ) params "lat_2" = true := by
  unfold build at ok
  by_cases h : ¬ Gen.engine.Params.flag (α := ℝ) params "lat_1" = true ∨
      ¬ Gen.engine.Params.flag (α := ℝ) params "lat_2" = true
  · simp only [ne_eq, not_true_eq_false, ite_false, if_pos h, bind, Except.bind, pure, Except.pure] at ok
    cases ok
  · push Not at h
    exact h

end ProjModel.Gen.projections.imw_p
