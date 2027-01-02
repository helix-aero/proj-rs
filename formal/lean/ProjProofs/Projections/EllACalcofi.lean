import ProjProofs.LemmasB
import ProjModel.Gen.projections.calcofi.s01

/-! # `calcofi` on the sphere: the origin of the grid and the refused latitudes -/

namespace ProjModel.Gen.projections.calcofi

open Real LemmasB

/-- On the sphere, the forward refuses exactly the latitudes within `1e-10` of a pole. -/
theorem Calcofi.sphere_refused (self : Calcofi ℝ) (hes : Gen.ellipsoid.Ellipsoid.es' self.frame.earth = 0)
    (lam phi : ℝ) :
    Calcofi.unit_forward self lam phi = .error Gen.engine.TransformError.OutsideDomain ↔
      |(|phi| - π / 2)| ≤ 1e-10 := by
  unfold Calcofi.unit_forward
  num_goal
  simp only [hes, show (0.0 : ℝ) = 0 by norm_num, decide_true, ite_true, EPS10,
    show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real, bind, Except.bind, pure, Except.pure]
  by_cases h : |(|phi| - π / 2)| ≤ 1e-10
  · simp only [if_pos h, iff_true_intro h, iff_true]; rfl
  · simp only [if_neg h, iff_false_intro h, iff_false]
    exact fun c => by cases c

/-- On the sphere, the point O of the CalCOFI grid is line 80, station 60, exactly. -/
theorem Calcofi.sphere_origin (self : Calcofi ℝ) (hes : Gen.ellipsoid.Ellipsoid.es' self.frame.earth = 0) :
    Calcofi.unit_forward self PT_O_LAMBDA PT_O_PHI = .ok (80, 60) := by
  have hp : (PT_O_PHI : ℝ) = 0.59602993955606354 := rfl
  have h3 := pi_gt_three
  have h0 : (0 : ℝ) < PT_O_PHI := by rw [hp]; norm_num
  have h1 : (PT_O_PHI : ℝ) < 1 := by rw [hp]; norm_num
  have hpole : ¬ |(|(PT_O_PHI : ℝ)| - π / 2)| ≤ 1e-10 := by
    rw [abs_of_pos h0, abs_of_neg (by linarith)]
    have : (1e-10 : ℝ) < 0.5 := by norm_num
    have : (PT_O_PHI : ℝ) < 0.6 := by rw [hp]; norm_num
    norm_num at *; linarith
  have ht : 0 < tan (π / 4 + 1 / 2 * PT_O_PHI) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith)
  have back : π / 2 - 2 * arctan (exp (-log (tan (π / 4 + 1 / 2 * PT_O_PHI)))) = PT_O_PHI := by
    rw [exp_neg, exp_log ht, ← tan_pi_div_two_sub, arctan_tan (by linarith) (by linarith [pi_pos])]
    ring
  unfold Calcofi.unit_forward mercator
  num_goal
  simp only [hes, show (0.0 : ℝ) = 0 by norm_num, decide_true, ite_true, EPS10,
    show (1.0e-10 : ℝ) = 1e-10 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num, show (2.0 : ℝ) = 2 by norm_num,
    fracPi2_real, fracPi4_real, bind, Except.bind, pure, Except.pure, if_neg hpole, sub_self, zero_mul, sub_zero,
    neg_add_cancel, zero_add, back, mul_zero, zero_div, add_zero]
  rw [show (PT_O_LINE : ℝ) = 80 by show (80.0 : ℝ) = 80; norm_num,
    show (PT_O_STATION : ℝ) = 60 by show (60.0 : ℝ) = 60; norm_num]

/-- The inverse of line 80, station 60 is the point O, exactly, on the sphere and on the ellipsoid. -/
theorem Calcofi.inverse_origin (self : Calcofi ℝ) :
    Calcofi.unit_inverse self 80 60 = .ok (PT_O_LAMBDA, PT_O_PHI) := by
  have a : (80 : ℝ) - PT_O_LINE = 0 := by show (80 : ℝ) - 80.0 = 0; norm_num
  have b : (60 : ℝ) - PT_O_STATION = 0 := by show (60 : ℝ) - 60.0 = 0; norm_num
  unfold Calcofi.unit_inverse
  num_goal
  simp only [a, b, mul_zero, zero_mul, sub_zero, sub_self, zero_div, add_zero]

end ProjModel.Gen.projections.calcofi
