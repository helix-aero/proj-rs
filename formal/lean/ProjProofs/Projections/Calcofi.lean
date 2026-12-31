import ProjProofs.LemmasA
import ProjProofs.Core.Frame
import ProjModel.Gen.projections.calcofi.s01

/-! # `calcofi`: the lines and stations of the California cooperative surveys -/

namespace ProjModel.Gen.projections.calcofi

open Real ProjModel.LotA

theorem unit_factors : |(LINE_TO_RAD : ℝ) * RAD_TO_DEG * 5 - 1| ≤ 1e-15 ∧ |(STATION_TO_RAD : ℝ) * RAD_TO_DEG * 15 - 1| ≤ 1e-15 := by
  unfold LINE_TO_RAD STATION_TO_RAD RAD_TO_DEG
  constructor <;> rw [abs_le] <;> constructor <;> norm_num

/-- On the sphere, the latitude comes back within `1e-14` radian from the line and station numbers, whatever the `+units` (`hu`: the
two factors of the unit are inverse of each other). -/
theorem Calcofi.sphere_latitude (self : Calcofi ℝ) (c d : Gen.engine.Coord ℝ)
    (hes : Gen.ellipsoid.Ellipsoid.es' self.frame.earth = 0) (hg : self.frame.geoc = false)
    (hu : self.frame.to_meter * self.frame.fr_meter = 1) (h : |c.y| ≤ π / 2)
    (ok : Calcofi.forward self c = .ok d) : ∃ g, Calcofi.inverse self d = .ok g ∧ |g.y - c.y| ≤ 1e-14 := by
  refine ⟨_, by unfold Calcofi.inverse; simp only [hg, Bool.false_eq_true, ite_false]; rfl, ?_⟩
  have hrot : (ROTATION : ℝ) = 0.52359877559829882 := rfl
  have hp := pi_gt_three
  have hp2 := pi_lt_d2
  have hcr : cos (ROTATION : ℝ) ≠ 0 := (cos_pos_of_abs (by rw [hrot, abs_of_pos (by norm_num)]; norm_num; linarith)).ne'
  have hsr : sin (ROTATION : ℝ) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by rw [hrot]; norm_num) (by rw [hrot]; norm_num; linarith)).ne'
  obtain ⟨u1, u2⟩ := unit_factors
  unfold Calcofi.forward Calcofi.unit_forward at ok
  rw [Gen.engine.latitude_gate_ok c.y h] at ok
  have ok_bind : ∀ {γ : Type} (x : ℝ) (f : ℝ → Except Gen.engine.TransformError γ), ((Except.ok x : Except Gen.engine.TransformError ℝ) >>= f) = f x := fun _ _ => rfl
  rw [ok_bind] at ok
  simp only [num_isNan, num_isFinite, num_abs, num_eq, num_sin, num_cos, num_atan, num_exp, fracPi2_real, hes, hg, lit0, lit2,
    not_lt.mpr h, Bool.false_eq_true, or_self, not_true_eq_false, decide_true, ite_true, ite_false, throw_error, pure_ok] at ok
  split at ok
  · cases ok
  · generalize ((_ : ℝ) * cos ROTATION * sin ROTATION + _) = w at ok
    cases ok
    have hr1 := arctan_pos.mpr (exp_pos (-w))
    have hr2 := arctan_lt_pi_div_two (exp (-w))
    set r := π / 2 - 2 * arctan (exp (-w)) with hr
    have hP : (PT_O_PHI : ℝ) = 0.59602993955606354 := rfl
    have hphi := abs_le.mp h
    simp only [num_sin, num_cos]
    have key : PT_O_PHI - LINE_TO_RAD * (PT_O_LINE - RAD_TO_DEG * (r - PT_O_PHI) * 5.0 / cos ROTATION - PT_O_LINE) * cos ROTATION -
        STATION_TO_RAD * (PT_O_STATION + RAD_TO_DEG * (r - c.y) * 15.0 / sin ROTATION - PT_O_STATION) * sin ROTATION - c.y =
        ((LINE_TO_RAD : ℝ) * RAD_TO_DEG * 5 - 1) * (r - PT_O_PHI) - ((STATION_TO_RAD : ℝ) * RAD_TO_DEG * 15 - 1) * (r - c.y) := by
      rw [show (5.0 : ℝ) = 5 by norm_num, show (15.0 : ℝ) = 15 by norm_num]
      generalize (LINE_TO_RAD : ℝ) = a
      generalize (STATION_TO_RAD : ℝ) = b
      generalize (RAD_TO_DEG : ℝ) = k
      generalize (PT_O_LINE : ℝ) = p
      generalize (PT_O_STATION : ℝ) = q
      generalize (PT_O_PHI : ℝ) = f
      field_simp
      ring
    have hm (v : ℝ) : self.frame.to_meter * (self.frame.fr_meter * v) = v := by rw [← mul_assoc, hu, one_mul]
    rw [hm, hm, key]
    have k1 : |r - PT_O_PHI| ≤ 3 := by rw [hP, abs_le]; norm_num; constructor <;> linarith
    have k2 : |r - c.y| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 1e-15 * 3 + 1e-15 * 4 := add_le_add (mul_le_mul u1 k1 (abs_nonneg _) (by norm_num)) (mul_le_mul u2 k2 (abs_nonneg _) (by norm_num))
      _ ≤ _ := by norm_num

end ProjModel.Gen.projections.calcofi
