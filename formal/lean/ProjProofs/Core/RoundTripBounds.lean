import ProjProofs.Core.RectifyingRoundTrip
import ProjProofs.Core.AuthalicRoundTrip
import ProjProofs.Projections.Rhealpix

/-! # What the meridian arc and the authalic latitude lose in a round trip -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-- The latitude of a meridian arc and back, for a third flattening up to `1/100`: under `2e-16` rad on the ellipsoids of
the Earth. -/
theorem Meridian.round_trip {n : ℝ} (hn : |n| ≤ 1 / 100) (φ : ℝ) :
    |Meridian.inverse (Meridian.new n) (Meridian.forward (Meridian.new n) φ) - φ| ≤ 3500 * |n| ^ 7 := by
  have hb := abs_le.mp hn
  have h1 : 0 < 1 + n := by linarith
  have hr : rectifying_radius n ≠ 0 := by rw [rectifying_radius_eq]; positivity
  have key := rectifying_round_trip hn φ
  unfold Meridian.inverse Meridian.forward Meridian.new
  rw [phi_to_mu, mu_to_phi] at key ⊢
  simp only [Option.map_some, Option.getD_some] at key ⊢
  num_goal
  rw [mul_div_cancel_left₀ _ hr]
  exact key

theorem series_n : (SERIES_N : ℝ) = 1 / 100 := by show (0.01 : ℝ) = 1 / 100; norm_num

/-- The authalic latitude and back, for a third flattening under `1/100`, where the program uses its series: under
`1e-16` rad on the ellipsoids of the Earth. -/
theorem authalic_round_trip_program {n : ℝ} (hn : |n| < 1 / 100) (φ sinφ e es one_es qp : ℝ) :
    |authalic_inverse (authalic_forward φ sinφ n e one_es qp) n e es one_es qp - φ| ≤ 1600 * |n| ^ 7 := by
  have key := authalic_round_trip hn.le φ
  have h1 : authalic_forward φ sinφ n e one_es qp = ((auxlat_coeffs n .Geographic .Authalic).map
      (auxlat_convert φ)).getD φ := by
    unfold authalic_forward
    simp only [Id.run, pure, series_n]
    num_goal
    rw [ite_eq_left hn]
  have h2 : ∀ β, authalic_inverse β n e es one_es qp = ((auxlat_coeffs n .Authalic .Geographic).map
      (auxlat_convert β)).getD β := by
    intro β
    unfold authalic_inverse
    simp only [Id.run, pure, series_n]
    num_goal
    rw [ite_eq_left hn]
  rw [h2, h1]
  rw [phi_to_xi, xi_to_phi] at key ⊢
  simp only [Option.map_some, Option.getD_some] at key ⊢
  exact key

end ProjModel.Gen.projmath

namespace ProjModel.Gen.projections.healpix

open Real LemmasB

/-- `healpix` and `rhealpix` on an ellipsoid of the Earth: what `Healpix.back` and `Rhealpix.back` leave to the authalic
series is under `1600 n⁷` rad. -/
theorem Healpix.latitude_near (self : Healpix ℝ) (hn : |self.n| < 1 / 100) (phi : ℝ) :
    |Healpix.auth_inverse self (Healpix.auth_forward self phi) - phi| ≤ 1600 * |self.n| ^ 7 := by
  unfold Healpix.auth_inverse Healpix.auth_forward
  by_cases he : self.ellipsoidal = true
  · simp only [he, ite_true]
    exact Gen.projmath.authalic_round_trip_program hn _ _ _ _ _ _
  · have he' : self.ellipsoidal = false := by simpa using he
    simp only [he', Bool.false_eq_true, ite_false, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg _) _)

end ProjModel.Gen.projections.healpix
