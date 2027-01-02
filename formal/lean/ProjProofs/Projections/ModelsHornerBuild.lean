import ProjProofs.Projections.Horner
import ProjProofs.LemmasB
import ProjModel.Gen.projections.models.horner.s02

/-! # `models/horner`: the coefficient lists and the degree -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.horner

open LotC

/-- A coefficient list that is read has exactly the number of values the degree asks for, so the sums stay inside it. -/
theorem coefficients_size (params : Gen.engine.Params) (key : String) (count : ℤ) (v : Array ℝ)
    (h : coefficients (α := ℝ) params key count = .ok (some v)) : (v.size : ℤ) = count := by
  unfold coefficients at h
  cases ht : Gen.engine.Params.text (α := ℝ) params key with
  | none => simp [ht, pure, Except.pure] at h
  | some text =>
    simp only [ht] at h
    generalize hs : (forIn (Rs.slice (Rs.split text (Rs.pChar ',')) 0 count) _ _ :
      Except Gen.engine.CreateError (Array ℝ)) = s at h
    cases s with
    | error e => simp [bind, Except.bind] at h
    | ok s =>
      simp only [bind, Except.bind] at h
      split_ifs at h with c
      all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.ok.injEq,
        Option.some.injEq, reduceCtorEq] at h
      all_goals
        subst h
        simpa using c

/-- Without `+deg`, `build` refuses. -/
theorem build_no_degree (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (h : Gen.engine.Params.integer (α := ℝ) params "deg" = .ok none) :
    build params frame = .error (.MissingArgument "deg") := by
  unfold build
  simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A degree out of `0..10000` is refused. -/
theorem build_bad_degree (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (d : ℤ)
    (h : Gen.engine.Params.integer (α := ℝ) params "deg" = .ok (some d)) (hd : d < 0 ∨ 10000 < d) :
    build params frame = .error (.IllegalValue "deg") := by
  unfold build
  have c : ¬ ((0 : ℤ) ≤ d ∧ d ≤ 10000) := by omega
  simp [h, c, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end ProjModel.Gen.projections.models.horner
