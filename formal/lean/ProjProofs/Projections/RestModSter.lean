import ProjProofs.LemmasB
import ProjModel.Gen.projections.mod_ster.s02

/-! # `mod_ster`: the centre of the projection goes to the origin -/

namespace ProjModel.Gen.projections.mod_ster

open Real LemmasB

/-- The polynomial of the modified stereographic projections has no constant term. -/
theorem zpoly1_zeroE7 (coeff : Array (Complex ℝ)) :
    (zpoly1 (⟨0, 0⟩ : Complex ℝ) coeff).re = 0 ∧ (zpoly1 (⟨0, 0⟩ : Complex ℝ) coeff).im = 0 := by
  unfold zpoly1
  simp only [Id.run, bind, pure]
  refine ⟨?_, ?_⟩ <;> (num_goal; simp)

/-- When `schio`, `cchio` are those of the conformal latitude of the centre, `(0, lat_0)` goes exactly to `(0, 0)`. -/
theorem ModSter.forward_originE7 (o : ModSter ℝ) (hs : o.schio = sin (conformal o.phi0 o.e))
    (hc : o.cchio = cos (conformal o.phi0 o.e)) : ModSter.forward o 0 o.phi0 = .ok (0, 0) := by
  have h2 : (1 : ℝ) + sin (conformal o.phi0 o.e) * sin (conformal o.phi0 o.e) +
      cos (conformal o.phi0 o.e) * cos (conformal o.phi0 o.e) * 1 = 2 := by
    linear_combination sin_sq_add_cos_sq (conformal o.phi0 o.e)
  have h3 : cos (conformal o.phi0 o.e) * sin (conformal o.phi0 o.e) -
      sin (conformal o.phi0 o.e) * cos (conformal o.phi0 o.e) * 1 = 0 := by ring
  have z := zpoly1_zeroE7 o.coeff
  unfold ModSter.forward
  num_goal
  simp only [hs, hc, sin_zero, cos_zero, h2, h3, mul_zero, if_neg (two_ne_zero' ℝ), z.1, z.2]

/-- On the sphere (`e = 0`) the conformal latitude is the latitude. -/
theorem conformal_sphereE7 (phi : ℝ) (h : |phi| < π / 2) : conformal phi 0 = phi := by
  obtain ⟨l, u⟩ := abs_lt.mp h
  unfold conformal
  num_goal
  simp only [zero_mul, sub_zero, add_zero, div_one, Real.one_rpow, mul_zero, mul_one]
  have h05 : (π / 2 + phi) * (1 / 2) = (π / 2 + phi) / 2 := by ring
  rw [h05, arctan_tan (by linarith) (by linarith)]
  ring

set_option maxHeartbeats 1000000 in
/-- Every `alsk` and `gs50` step, ellipsoidal or spherical, satisfies the hypothesis of `ModSter.forward_originE7`:
its centre `(0, lat_0)` goes to the origin. -/
theorem build_alaskaE7 (name : String) (hn : name = "alsk" ∨ name = "gs50") (params : Gen.engine.Params)
    (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ) (ok : build name params frame = .ok (some step)) :
    ∃ o : ModSter ℝ, ∃ placed : Gen.engine.Frame ℝ,
      step = Gen.engine.classic_step placed (ModSter.toKernel o) ∧ placed.phi0 = o.phi0 ∧
        ModSter.forward o 0 o.phi0 = .ok (0, 0) := by
  have rad : ∀ d : ℝ, 0 ≤ d → d < 90 → |Rs.toRadians d| < π / 2 := by
    intro d h0 h1
    have e : (Rs.toRadians d : ℝ) = d * (π / 180) := by
      show d * (π / (180.0 : ℝ)) = _
      norm_num
    rw [e, abs_of_nonneg (mul_nonneg h0 (by positivity))]
    nlinarith [pi_pos]
  have sph : ∀ d : ℝ, 0 ≤ d → d < 90 → conformal (Rs.toRadians d) (Num.sqrt (0.0 : ℝ)) = Rs.toRadians d := by
    intro d h0 h1
    rw [num_sqrt, show (0.0 : ℝ) = 0 by norm_num, sqrt_zero]
    exact conformal_sphereE7 _ (rad d h0 h1)
  have es : ¬ Num.eq (ALASKA_ES : ℝ) (0.0 : ℝ) := by
    simp only [num_eq, ALASKA_ES, num_ofScientific]; norm_num
  have z : Num.eq (0.0 : ℝ) (0.0 : ℝ) := by simp only [num_eq]
  unfold build at ok
  rcases hn with rfl | rfl <;>
    by_cases he : Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) frame.earth) (0.0 : ℝ) <;>
    (simp only [he, es, z, decide_true, decide_false, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
       Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at ok
     cases hr : Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a")
       (Gen.ellipsoid.Ellipsoid.try_from_a_es (α := ℝ) 6370997.0 0.0) <;>
     cases hr' : Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a")
       (Gen.ellipsoid.Ellipsoid.try_from_a_es (α := ℝ) 6378206.4 ALASKA_ES) <;>
     simp (config := { decide := true }) [hr, hr'] at ok
     all_goals
       subst ok
       refine ⟨_, _, rfl, rfl, ModSter.forward_originE7 _ ?_ ?_⟩
     all_goals
       first
       | rfl
       | exact (congrArg Real.sin (sph _ (by norm_num) (by norm_num))).symm
       | exact (congrArg Real.cos (sph _ (by norm_num) (by norm_num))).symm)

end ProjModel.Gen.projections.mod_ster
