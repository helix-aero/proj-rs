import ProjProofs.LemmasB
import ProjModel.Gen.projections.stere.s01

/-! # `stere` on the sphere: the refused points and the pole -/

namespace ProjModel.Gen.projections.stere

open Real LemmasB

/-- Sphere, oblique aspect: refused exactly when `1 + cos z ≤ 1e-10`, `z` the angle from the origin, that is next to
its antipode. -/
theorem Stere.oblique_refused (self : Stere ℝ) (hm : self.mode = .Oblique) (lam phi : ℝ) :
    Stere.forward_sphere self lam phi = .error Gen.engine.TransformError.OutsideDomain ↔
      1 + self.sinph0 * sin phi + self.cosph0 * cos phi * cos lam ≤ 1e-10 := by
  unfold Stere.forward_sphere
  simp only [hm, reduceCtorEq, ite_false, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [show (1.0 : ℝ) = 1 by norm_num, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num]
  by_cases h : 1 + self.sinph0 * sin phi + self.cosph0 * cos phi * cos lam ≤ 1e-10
  · simp only [if_pos h, iff_true_intro h, iff_true]; rfl
  · simp only [if_neg h, iff_false_intro h, iff_false]
    exact fun c => by cases c

/-- Sphere, north polar aspect: refused exactly within `1e-8` of the south pole. -/
theorem Stere.north_refused (self : Stere ℝ) (hm : self.mode = .North) (lam phi : ℝ) :
    Stere.forward_sphere self lam phi = .error Gen.engine.TransformError.OutsideDomain ↔ |phi + π / 2| < 1e-8 := by
  have e : |(-phi) - π / 2| = |phi + π / 2| := by rw [← abs_neg]; ring_nf
  unfold Stere.forward_sphere
  simp only [hm, reduceCtorEq, ite_false, ite_true, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [TOL, show (1.0e-8 : ℝ) = 1e-8 by norm_num, fracPi2_real, e]
  by_cases h : |phi + π / 2| < 1e-8
  · simp only [if_pos h, iff_true_intro h, iff_true]; rfl
  · simp only [if_neg h, iff_false_intro h, iff_false]
    exact fun c => by cases c

/-- Sphere, north polar aspect: the north pole is the origin of the plane. -/
theorem Stere.north_pole (self : Stere ℝ) (hm : self.mode = .North) (lam : ℝ) :
    Stere.forward_sphere self lam (π / 2) = .ok (0, 0) := by
  have h : ¬ |(-(π / 2)) - π / 2| < 1e-8 := by
    rw [show -(π / 2) - π / 2 = -π by ring, abs_neg, abs_of_pos pi_pos]
    have := pi_gt_three
    norm_num; linarith
  have z : π / 4 + 1 / 2 * -(π / 2) = 0 := by ring
  unfold Stere.forward_sphere
  simp only [hm, reduceCtorEq, ite_false, ite_true, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [TOL, show (1.0e-8 : ℝ) = 1e-8 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num, fracPi2_real,
    fracPi4_real, if_neg h, z, tan_zero, mul_zero, zero_mul]

/-- Sphere, south polar aspect: refused exactly within `1e-8` of the north pole. -/
theorem Stere.south_refused (self : Stere ℝ) (hm : self.mode = .South) (lam phi : ℝ) :
    Stere.forward_sphere self lam phi = .error Gen.engine.TransformError.OutsideDomain ↔ |phi - π / 2| < 1e-8 := by
  unfold Stere.forward_sphere
  simp only [hm, reduceCtorEq, ite_false, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [TOL, show (1.0e-8 : ℝ) = 1e-8 by norm_num, fracPi2_real]
  by_cases h : |phi - π / 2| < 1e-8
  · simp only [if_pos h, iff_true_intro h, iff_true]; rfl
  · simp only [if_neg h, iff_false_intro h, iff_false]
    exact fun c => by cases c

/-- Sphere, south polar aspect: the south pole is the origin of the plane. -/
theorem Stere.south_pole (self : Stere ℝ) (hm : self.mode = .South) (lam : ℝ) :
    Stere.forward_sphere self lam (-(π / 2)) = .ok (0, 0) := by
  have h : ¬ |(-(π / 2)) - π / 2| < 1e-8 := by
    rw [show -(π / 2) - π / 2 = -π by ring, abs_neg, abs_of_pos pi_pos]
    have := pi_gt_three
    norm_num; linarith
  have z : π / 4 + 1 / 2 * -(π / 2) = 0 := by ring
  unfold Stere.forward_sphere
  simp only [hm, reduceCtorEq, ite_false, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [TOL, show (1.0e-8 : ℝ) = 1e-8 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num, fracPi2_real,
    fracPi4_real, if_neg h, z, tan_zero, mul_zero, zero_mul]

end ProjModel.Gen.projections.stere
