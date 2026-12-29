import ProjProofs.LemmasB
import ProjModel.Gen.projections.healpix.s02

/-! # `healpix`, `rhealpix`: the radius the kernel works on -/

namespace ProjModel.Gen.projections.healpix

open Real LemmasB

set_option maxHeartbeats 1000000 in
/-- On a sphere the frame is untouched and `qp = 2`. On an ellipsoid the semi-major axis is replaced by
`a sqrt(qp / 2)` (the authalic radius), same `es`, and the kernel carries that `qp`. -/
theorem build_radiusE7 (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (step : Gen.engine.Step ℝ) (ok : build name params frame = .ok (some step)) :
    ∃ o : Healpix ℝ, ∃ placed : Gen.engine.Frame ℝ,
      step = Gen.engine.classic_step placed (Healpix.toKernel o) ∧
      (frame.earth.es' = 0 → placed = frame ∧ o.qp = 2) ∧
      (frame.earth.es' ≠ 0 →
        o.qp = Gen.projmath.authalic_q 1.0 frame.earth.e' (Gen.ellipsoid.Ellipsoid.one_es frame.earth) ∧
        Gen.ellipsoid.Ellipsoid.try_from_a_es (frame.earth.a' * √(0.5 * o.qp)) frame.earth.es' = .ok placed.earth) := by
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold build at ok
  by_cases he : frame.earth.es' = 0
  · have he' : Num.eq frame.earth.es' (0.0 : ℝ) := by simp only [num_eq, z0]; exact he
    simp only [he', not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind, Except.bind, pure,
      Except.pure] at ok
    split at ok
    · generalize Gen.engine.Params.radians (α := ℝ) params _ = r at ok
      cases r <;> simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at ok
      exact ⟨_, _, ok.symm, fun _ => ⟨rfl, two⟩, fun h => absurd he h⟩
    · generalize square (α := ℝ) params "north_square" = r at ok
      generalize square (α := ℝ) params "south_square" = s at ok
      cases r <;> cases s <;> simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at ok
      exact ⟨_, _, ok.symm, fun _ => ⟨rfl, two⟩, fun h => absurd he h⟩
    · cases ok
  · have he' : ¬ Num.eq frame.earth.es' (0.0 : ℝ) := by simp only [num_eq, z0]; exact he
    simp only [he', not_false_eq_true, decide_true, ite_true, bind, Except.bind, pure, Except.pure] at ok
    generalize hq : Gen.projmath.authalic_q (α := ℝ) 1.0 frame.earth.e' (Gen.ellipsoid.Ellipsoid.one_es frame.earth) = q
      at ok
    generalize ht : Gen.ellipsoid.Ellipsoid.try_from_a_es (α := ℝ) _ _ = t at ok
    cases t with
    | error x => cases ok
    | ok v =>
      simp only [Except.mapError] at ok
      split at ok
      · generalize Gen.engine.Params.radians (α := ℝ) params _ = r at ok
        cases r <;> simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at ok
        exact ⟨_, _, ok.symm, fun h => absurd h he, fun _ => ⟨rfl, ht⟩⟩
      · generalize square (α := ℝ) params "north_square" = r at ok
        generalize square (α := ℝ) params "south_square" = s at ok
        cases r <;> cases s <;> simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at ok
        exact ⟨_, _, ok.symm, fun h => absurd h he, fun _ => ⟨rfl, ht⟩⟩
      · cases ok

end ProjModel.Gen.projections.healpix
