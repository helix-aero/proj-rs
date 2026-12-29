import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.projections.healpix.s02

/-! # `healpix`, `rhealpix`: the radius the kernel works on -/

namespace ProjModel.Gen.projections.healpix

open Real LemmasB

/-- The frame of the parameters is kept, ellipsoid included; the kernel multiplies by the authalic radius over the semi-major
axis, `√(qp / 2)`. PROJ 9.9.1 puts that radius in the ellipsoid instead, and the scale factors it answers are wrong. -/
theorem build_radiusE7 (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (step : Gen.engine.Step ℝ) (ok : build name params frame = .ok (some step)) :
    ∃ o : Healpix ℝ, step = Gen.engine.classic_step frame (Healpix.toKernel o) ∧ o.radius = √(0.5 * o.qp) ∧
      (frame.earth.es' = 0 → o.qp = 2) ∧
      (frame.earth.es' ≠ 0 →
        o.qp = Gen.projmath.authalic_q 1.0 frame.earth.e' (Gen.ellipsoid.Ellipsoid.one_es frame.earth)) := by
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  have q0 : frame.earth.es' = 0 → (if decide ¬ Num.eq frame.earth.es' (0.0 : ℝ) = true then
      Gen.projmath.authalic_q 1.0 frame.earth.e' (Gen.ellipsoid.Ellipsoid.one_es frame.earth) else (2.0 : ℝ)) = 2 := by
    intro h; simp only [num_eq, z0, h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, two]
  have q1 : frame.earth.es' ≠ 0 → (if decide ¬ Num.eq frame.earth.es' (0.0 : ℝ) = true then
      Gen.projmath.authalic_q 1.0 frame.earth.e' (Gen.ellipsoid.Ellipsoid.one_es frame.earth) else (2.0 : ℝ)) =
        Gen.projmath.authalic_q 1.0 frame.earth.e' (Gen.ellipsoid.Ellipsoid.one_es frame.earth) := by
    intro h; exact ite_eq_left (by simpa [num_eq, z0] using h)
  unfold build at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, -, ok⟩ := LotC.bind_eq_ok ok
    cases ok
    exact ⟨_, rfl, rfl, q0, q1⟩
  · obtain ⟨_, -, ok⟩ := LotC.bind_eq_ok ok
    obtain ⟨_, -, ok⟩ := LotC.bind_eq_ok ok
    cases ok
    exact ⟨_, rfl, rfl, q0, q1⟩
  · cases ok

end ProjModel.Gen.projections.healpix
