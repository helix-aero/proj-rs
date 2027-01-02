import ProjProofs.Projections.Stere
import ProjProofs.Core.Lcc

/-! # `stere` on the sphere, polar aspects: conformality and point scale -/

namespace ProjModel.Gen.projections.stere

open Real LemmasB projmath Filter Topology

namespace FlatJ5

noncomputable def px (o : Stere ℝ) (lam phi : ℝ) : ℝ := ((Stere.forward_sphere o lam phi).toOption.getD (0, 0)).1
noncomputable def py (o : Stere ℝ) (lam phi : ℝ) : ℝ := ((Stere.forward_sphere o lam phi).toOption.getD (0, 0)).2

theorem tan_half {phi : ℝ} (h : |phi| < π / 2) : tan (π / 4 - phi / 2) = cos phi / (1 + sin phi) := by
  have := abs_lt.mp h
  have h3 : 0 < cos (π / 4 - phi / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : cos phi = sin (2 * (π / 4 - phi / 2)) := by rw [← sin_pi_div_two_sub]; congr 1; ring
  have h2 : 1 + sin phi = 2 * cos (π / 4 - phi / 2) ^ 2 := by
    rw [← cos_pi_div_two_sub, show π / 2 - phi = 2 * (π / 4 - phi / 2) by ring, cos_two_mul]; ring
  rw [h1, h2, sin_two_mul, tan_eq_sin_div_cos]
  field_simp

theorem one_add_sin_pos {phi : ℝ} (h : |phi| < π / 2) : 0 < 1 + sin phi := by
  have := abs_lt.mp (abs_sin_lt_one h)
  linarith

theorem hasDerivAt_rad (A : ℝ) {phi : ℝ} (h : |phi| < π / 2) :
    HasDerivAt (fun p => A * (cos p / (1 + sin p))) (-(A / (1 + sin phi))) phi := by
  have h1 := (one_add_sin_pos h).ne'
  have := ((hasDerivAt_cos phi).div ((hasDerivAt_sin phi).const_add 1) h1).const_mul A
  refine this.congr_deriv ?_
  have h2 : cos phi * cos phi = 1 - sin phi * sin phi := by linear_combination sin_sq_add_cos_sq phi
  rw [h2]
  field_simp
  ring

theorem forward_north (o : Stere ℝ) (hm : o.mode = .North) (lam phi : ℝ) (h : |phi| < π / 2 - 1e-8) :
    px o lam phi = o.akm1 * (cos phi / (1 + sin phi)) * sin lam ∧
    py o lam phi = -(o.akm1 * (cos phi / (1 + sin phi)) * cos lam) := by
  have h' : |phi| < π / 2 := lt_trans h (by norm_num)
  have far : ¬ |-phi - π / 2| < 1e-8 := by
    have := abs_lt.mp h
    rw [abs_of_nonpos (by linarith)]
    linarith
  have e : Stere.forward_sphere o lam phi =
      .ok (sin lam * (o.akm1 * tan (π / 4 - phi / 2)), o.akm1 * tan (π / 4 - phi / 2) * -cos lam) := by
    have ht : π / 4 + 1 / 2 * -phi = π / 4 - phi / 2 := by ring
    unfold Stere.forward_sphere
    simp only [hm]
    num_goal
    simp only [fracPi2_real, fracPi4_real, TOL, show (1.0e-8 : ℝ) = 1e-8 by norm_num,
      show (0.5 : ℝ) = 1 / 2 by norm_num, ite_true]
    rw [ite_eq_right far, ht]
  unfold px py
  rw [e, tan_half h']
  exact ⟨by show sin lam * _ = _; ring, by show _ * -cos lam = _; ring⟩

theorem forward_south (o : Stere ℝ) (hm : o.mode = .South) (lam phi : ℝ) (h : |phi| < π / 2 - 1e-8) :
    px o lam phi = o.akm1 * (cos (-phi) / (1 + sin (-phi))) * sin lam ∧
    py o lam phi = o.akm1 * (cos (-phi) / (1 + sin (-phi))) * cos lam := by
  have h' : |-phi| < π / 2 := by rw [abs_neg]; exact lt_trans h (by norm_num)
  have far : ¬ |phi - π / 2| < 1e-8 := by
    have := abs_lt.mp h
    rw [abs_of_nonpos (by linarith)]
    linarith
  have e : Stere.forward_sphere o lam phi =
      .ok (sin lam * (o.akm1 * tan (π / 4 - -phi / 2)), o.akm1 * tan (π / 4 - -phi / 2) * cos lam) := by
    have ht : π / 4 + 1 / 2 * phi = π / 4 - -phi / 2 := by ring
    unfold Stere.forward_sphere
    simp only [hm]
    num_goal
    simp only [fracPi2_real, fracPi4_real, TOL, show (1.0e-8 : ℝ) = 1e-8 by norm_num,
      show (0.5 : ℝ) = 1 / 2 by norm_num, reduceCtorEq, ite_false]
    rw [ite_eq_right far, ht]
  unfold px py
  rw [e, tan_half h']
  exact ⟨by show sin lam * _ = _; ring, by show _ * cos lam = _; ring⟩

end FlatJ5

open FlatJ5

/-- **North polar stereographic on the sphere**: conformal, point scale `akm1 / (1 + sin φ)`. -/
theorem Stere.flat_north_conformal (o : Stere ℝ) (hm : o.mode = .North) (hk : 0 < o.akm1) (lam phi : ℝ)
    (h : |phi| < π / 2 - 1e-8) :
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => px o l phi) ux lam ∧ HasDerivAt (fun l => py o l phi) uy lam ∧
      HasDerivAt (fun p => px o lam p) vx phi ∧ HasDerivAt (fun p => py o lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      ux ^ 2 + uy ^ 2 = (o.akm1 / (1 + sin phi) * cos phi) ^ 2 ∧ vx ^ 2 + vy ^ 2 = (o.akm1 / (1 + sin phi)) ^ 2 := by
  have h' : |phi| < π / 2 := lt_trans h (by norm_num)
  have hc := cos_pos' h'
  have hD := one_add_sin_pos h'
  have hsl := sin_sq_add_cos_sq lam
  have hr := hasDerivAt_rad o.akm1 h'
  have hev : ∀ᶠ p in 𝓝 phi, |p| < π / 2 - 1e-8 := (continuous_abs.tendsto phi).eventually (gt_mem_nhds h)
  have ex : (fun l => px o l phi) = fun l => o.akm1 * (cos phi / (1 + sin phi)) * sin l :=
    funext fun l => (forward_north o hm l phi h).1
  have ey : (fun l => py o l phi) = fun l => -(o.akm1 * (cos phi / (1 + sin phi)) * cos l) :=
    funext fun l => (forward_north o hm l phi h).2
  refine ⟨o.akm1 * (cos phi / (1 + sin phi)) * cos lam, o.akm1 * (cos phi / (1 + sin phi)) * sin lam,
    -(o.akm1 / (1 + sin phi)) * sin lam, o.akm1 / (1 + sin phi) * cos lam, ?_, ?_, ?_, ?_, by ring, ?_, ?_, ?_⟩
  · rw [ex]; exact (hasDerivAt_sin lam).const_mul _
  · rw [ey]; exact (((hasDerivAt_cos lam).const_mul _).neg).congr_deriv (by ring)
  · refine (hr.mul_const (sin lam)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (forward_north o hm lam p hp).1
  · refine (((hr.mul_const (cos lam)).neg).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (forward_north o hm lam p hp).2
  · have : o.akm1 * (cos phi / (1 + sin phi)) * cos lam * (o.akm1 / (1 + sin phi) * cos lam) -
        o.akm1 * (cos phi / (1 + sin phi)) * sin lam * (-(o.akm1 / (1 + sin phi)) * sin lam) =
        (o.akm1 / (1 + sin phi)) ^ 2 * cos phi := by
      linear_combination ((o.akm1 / (1 + sin phi)) ^ 2 * cos phi) * hsl
    rw [this]
    exact mul_pos (pow_pos (div_pos hk hD) 2) hc
  · linear_combination (o.akm1 / (1 + sin phi) * cos phi) ^ 2 * hsl
  · linear_combination (o.akm1 / (1 + sin phi)) ^ 2 * hsl

/-- **South polar stereographic on the sphere**: conformal, point scale `akm1 / (1 - sin φ)`. -/
theorem Stere.flat_south_conformal (o : Stere ℝ) (hm : o.mode = .South) (hk : 0 < o.akm1) (lam phi : ℝ)
    (h : |phi| < π / 2 - 1e-8) :
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => px o l phi) ux lam ∧ HasDerivAt (fun l => py o l phi) uy lam ∧
      HasDerivAt (fun p => px o lam p) vx phi ∧ HasDerivAt (fun p => py o lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      ux ^ 2 + uy ^ 2 = (o.akm1 / (1 - sin phi) * cos phi) ^ 2 ∧ vx ^ 2 + vy ^ 2 = (o.akm1 / (1 - sin phi)) ^ 2 := by
  have h' : |-phi| < π / 2 := by rw [abs_neg]; exact lt_trans h (by norm_num)
  have hc : 0 < cos phi := by simpa using cos_pos' h'
  have hD : 0 < 1 - sin phi := by simpa [sub_eq_add_neg] using one_add_sin_pos h'
  have hsl := sin_sq_add_cos_sq lam
  have hr : HasDerivAt (fun p => o.akm1 * (cos (-p) / (1 + sin (-p)))) (o.akm1 / (1 - sin phi)) phi := by
    have := (hasDerivAt_rad o.akm1 h').comp phi (hasDerivAt_neg phi)
    refine this.congr_deriv ?_
    rw [sin_neg, ← sub_eq_add_neg]; ring
  have hev : ∀ᶠ p in 𝓝 phi, |p| < π / 2 - 1e-8 := (continuous_abs.tendsto phi).eventually (gt_mem_nhds h)
  have er : o.akm1 * (cos (-phi) / (1 + sin (-phi))) = o.akm1 / (1 - sin phi) * cos phi := by
    rw [cos_neg, sin_neg, ← sub_eq_add_neg]; ring
  have ex : (fun l => px o l phi) = fun l => o.akm1 / (1 - sin phi) * cos phi * sin l :=
    funext fun l => by rw [(forward_south o hm l phi h).1, er]
  have ey : (fun l => py o l phi) = fun l => o.akm1 / (1 - sin phi) * cos phi * cos l :=
    funext fun l => by rw [(forward_south o hm l phi h).2, er]
  refine ⟨o.akm1 / (1 - sin phi) * cos phi * cos lam, -(o.akm1 / (1 - sin phi) * cos phi * sin lam),
    o.akm1 / (1 - sin phi) * sin lam, o.akm1 / (1 - sin phi) * cos lam, ?_, ?_, ?_, ?_, by ring, ?_, ?_, ?_⟩
  · rw [ex]; exact (hasDerivAt_sin lam).const_mul _
  · rw [ey]; exact ((hasDerivAt_cos lam).const_mul _).congr_deriv (by ring)
  · refine (hr.mul_const (sin lam)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (forward_south o hm lam p hp).1
  · refine (hr.mul_const (cos lam)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (forward_south o hm lam p hp).2
  · have : o.akm1 / (1 - sin phi) * cos phi * cos lam * (o.akm1 / (1 - sin phi) * cos lam) -
        -(o.akm1 / (1 - sin phi) * cos phi * sin lam) * (o.akm1 / (1 - sin phi) * sin lam) =
        (o.akm1 / (1 - sin phi)) ^ 2 * cos phi := by
      linear_combination ((o.akm1 / (1 - sin phi)) ^ 2 * cos phi) * hsl
    rw [this]
    exact mul_pos (pow_pos (div_pos hk hD) 2) hc
  · linear_combination (o.akm1 / (1 - sin phi) * cos phi) ^ 2 * hsl
  · linear_combination (o.akm1 / (1 - sin phi)) ^ 2 * hsl

end ProjModel.Gen.projections.stere
