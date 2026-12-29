import ProjProofs.Reals
import ProjModel.Gen.projections.aeqd.s01

/-!
# The ellipsoidal `aeqd` is the polar coordinates of the geodesic solver

Whatever the solver answers: the forward puts the place at its distance in its azimuth, the inverse asks the solver for the
place at the distance and in the azimuth of the point, and the projection adds no error of its own.
-/

namespace ProjModel.PaAeqd

open Real

section ops
variable (a b : ℝ)
theorem nadd : @HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b = a + b := rfl
theorem nsub : @HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b = a - b := rfl
theorem nmul : @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Num.toMul) a b = a * b := rfl
theorem ndiv : @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Num.toDiv) a b = a / b := rfl
theorem nneg : @Neg.neg ℝ Num.toNeg a = -a := rfl
theorem nlt : @LT.lt ℝ Num.toLT a b = (a < b) := rfl
theorem nle : @LE.le ℝ Num.toLE a b = (a ≤ b) := rfl
theorem ngt : @GT.gt ℝ Num.toLT a b = (b < a) := rfl
theorem nge : @GE.ge ℝ Num.toLE a b = (b ≤ a) := rfl
theorem lit0 : (0.0 : ℝ) = 0 := by norm_num
theorem lit1 : (1.0 : ℝ) = 1 := by norm_num
theorem lit2 : (2.0 : ℝ) = 2 := by norm_num
theorem lit05 : (0.5 : ℝ) = 1 / 2 := by norm_num
end ops

theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- Reads the generated term over `ℝ`. -/
macro "pa_aeqd" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


theorem rad_deg (x : ℝ) : Gen.geodesic.radians (Gen.geodesic.degrees x) = x := by
  have := pi_pos.ne'
  unfold Gen.geodesic.radians Gen.geodesic.degrees Gen.geodesic.DEG_TO_RAD
  pa_aeqd
  field_simp

theorem deg_rad (x : ℝ) : Gen.geodesic.degrees (Gen.geodesic.radians x) = x := by
  have := pi_pos.ne'
  unfold Gen.geodesic.radians Gen.geodesic.degrees Gen.geodesic.DEG_TO_RAD
  pa_aeqd
  field_simp

end ProjModel.PaAeqd

namespace ProjModel.Gen.projections.aeqd

open Real PaAeqd

/-- The distance of a drawn point to the origin is the geodesic distance of the place to the centre, and its direction the
azimuth. -/
theorem Aeqd.pa_forward_geodesic (s : Aeqd ℝ) (earth : geodesic.Geodesic ℝ) (lam phi d az : ℝ)
    (far : ¬ (|lam| < EPS10 ∧ |phi - s.phi0| < EPS10))
    (h : geodesic.Geodesic.inverse earth (geodesic.degrees s.phi0) 0 (geodesic.degrees phi) (geodesic.degrees lam) = (d, az)) :
    ∃ x y, Aeqd.forward_geodesic s earth lam phi = .ok (x, y) ∧ x ^ 2 + y ^ 2 = d ^ 2 ∧
      x = d * sin (geodesic.radians az) ∧ y = d * cos (geodesic.radians az) := by
  unfold Aeqd.forward_geodesic
  pa_aeqd
  rw [ite_eq_right far, h]
  exact ⟨_, _, rfl, by linear_combination d ^ 2 * sin_sq_add_cos_sq (geodesic.radians az), rfl, rfl⟩

/-- If the direct problem of the solver undoes its inverse problem at a place, the inverse of the projection gives the place
back exactly, 1e-10 m or more from the centre. -/
theorem Aeqd.pa_geodesic_round_trip (s : Aeqd ℝ) (earth : geodesic.Geodesic ℝ) (lam phi d az x y : ℝ)
    (far : ¬ (|lam| < EPS10 ∧ |phi - s.phi0| < EPS10)) (hd : EPS10 ≤ d)
    (ha : geodesic.radians az ∈ Set.Ioc (-π) π)
    (h : geodesic.Geodesic.inverse earth (geodesic.degrees s.phi0) 0 (geodesic.degrees phi) (geodesic.degrees lam) = (d, az))
    (back : geodesic.Geodesic.direct earth (geodesic.degrees s.phi0) 0 az d = (geodesic.degrees phi, geodesic.degrees lam))
    (ok : Aeqd.forward_geodesic s earth lam phi = .ok (x, y)) :
    Aeqd.inverse_geodesic s earth x y = .ok (lam, phi) := by
  have hE : (0 : ℝ) < EPS10 := by unfold EPS10; norm_num
  have h0 : 0 < d := lt_of_lt_of_le hE hd
  obtain ⟨x', y', ok', h1, h2, h3⟩ := Aeqd.pa_forward_geodesic s earth lam phi d az far h
  rw [ok] at ok'
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok'
  obtain ⟨rfl, rfl⟩ := ok'
  have hr : √(x ^ 2 + y ^ 2) = d := by rw [h1, sqrt_sq h0.le]
  have harg : Complex.arg ⟨y, x⟩ = geodesic.radians az := by
    rw [show (⟨y, x⟩ : ℂ) = (d : ℂ) * (Complex.cos (geodesic.radians az : ℝ) + Complex.sin (geodesic.radians az : ℝ) * Complex.I) by
      apply Complex.ext <;> simp [h2, h3, ← Complex.ofReal_cos, ← Complex.ofReal_sin]]
    exact Complex.arg_mul_cos_add_sin_mul_I h0 ha
  unfold Aeqd.inverse_geodesic
  pa_aeqd
  rw [hr, ite_eq_right (not_lt.mpr hd), harg, deg_rad, back]
  simp only [rad_deg]

end ProjModel.Gen.projections.aeqd
