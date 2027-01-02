import ProjProofs.Core.Projmath
import ProjModel.Gen.merc.s00

/-! # `merc`: the Mercator projection -/

namespace ProjModel.Gen.merc

open Real LemmasB projmath

/-- On the sphere the inverse gives back every point off the poles. -/
theorem Mercator.sphere_round_trip (self : Mercator ℝ) (hk : self.k0 ≠ 0) (hm : self.model = .Sphere) (lam phi : ℝ)
    (h : |phi| < π / 2) :
    Mercator.inv_unit self (Mercator.fwd_unit self lam phi).1 (Mercator.fwd_unit self lam phi).2 = .ok (lam, phi) := by
  have := abs_lt.mp h
  unfold Mercator.inv_unit Mercator.fwd_unit
  simp only [hm]
  num_goal
  rw [mul_div_cancel_left₀ _ hk, mul_div_cancel_left₀ _ hk, Real.sinh_arsinh, arctan_tan (by linarith) (by linarith)]

/-- The whole spherical transform, metres and offsets included: `inverse_over` undoes `forward_rad_over`. -/
theorem Mercator.sphere_round_trip_over (self : Mercator ℝ) (ha : self.a ≠ 0) (hk : self.k0 ≠ 0)
    (hm : self.model = .Sphere) (lon lat : ℝ) (h : |lat| < π / 2) (xy : Gen.coord.Projected ℝ)
    (ok : Mercator.forward_rad_over self lon lat = .ok xy) :
    Mercator.inverse_over self xy = .ok { lon_deg := Rs.toDegrees lon, lat_deg := Rs.toDegrees lat } := by
  have hm' := abs_lt.mp h
  have hr := Mercator.sphere_round_trip self hk hm (lon - self.lam0) lat h
  unfold Mercator.forward_rad_over Mercator.project at ok
  num_at ok
  have hc : Rs.clampF lat (-(π / 2)) (π / 2) = lat := by
    unfold Rs.clampF
    num_goal
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hl : ¬ π / 2 + 1.0e-12 < |lat| := by
    have : (0 : ℝ) < 1.0e-12 := by norm_num
    linarith
  rw [ite_eq_right hl, hc] at ok
  simp only [Except.ok.injEq] at ok
  unfold Mercator.inverse_over
  rw [← ok]
  simp only [Gen.coord.Projected.is_finite]
  num_goal
  simp only [add_sub_cancel_right, mul_div_cancel_left₀ _ ha, hr, Bool.and_self, not_true_eq_false, ite_false,
    sub_add_cancel]

/-- The latitude is refused exactly beyond `90° + 1e-12`. -/
theorem Mercator.domain (self : Mercator ℝ) (lon lat : ℝ) :
    (∃ xy, Mercator.forward_rad_over self lon lat = .ok xy) ↔ |lat| ≤ π / 2 + 1.0e-12 := by
  unfold Mercator.forward_rad_over Mercator.project
  num_goal
  constructor
  · rintro ⟨xy, h⟩
    split at h
    · cases h
    · rename_i hn; exact not_lt.mp hn
  · intro h
    rw [ite_eq_right (not_lt.mpr h)]
    exact ⟨_, rfl⟩

/-- Conformal on the sphere: the scale along the meridian, `dy/dφ`, is the scale along the parallel, `dx/dλ / cos φ`;
both are `k0 / cos φ`. -/
theorem Mercator.sphere_conformal (self : Mercator ℝ) (hm : self.model = .Sphere) (lam phi : ℝ) (h : |phi| < π / 2) :
    HasDerivAt (fun t => (Mercator.fwd_unit self lam t).2) (self.k0 / cos phi) phi ∧
      HasDerivAt (fun t => (Mercator.fwd_unit self t phi).1) self.k0 lam := by
  have hc := cos_pos' h
  unfold Mercator.fwd_unit
  simp only [hm]
  num_goal
  constructor
  · have := ((hasDerivAt_arsinh (tan phi)).comp phi (hasDerivAt_tan hc.ne')).const_mul self.k0
    refine this.congr_deriv ?_
    have e : √(1 + tan phi ^ 2) = 1 / cos phi := by
      rw [show 1 + tan phi ^ 2 = (1 / cos phi) ^ 2 by
        rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq phi], sqrt_sq (by positivity)]
    rw [e]
    field_simp
  · simpa using (hasDerivAt_id lam).const_mul self.k0

/-- `arsinh (tan φ)` is `artanh (sin φ)`. -/
theorem arsinh_tan {phi : ℝ} (h : |phi| < π / 2) : arsinh (sin phi / cos phi) = artanh (sin phi) := by
  rw [← arsinh_sinh (artanh (sin phi)), sinh_artanh (abs_lt.mp (abs_sin_lt_one h)),
    show 1 - sin phi ^ 2 = cos phi ^ 2 by linarith [sin_sq_add_cos_sq phi], sqrt_sq (cos_pos' h).le]

/-- On the ellipsoid the northing is `k0` times the isometric latitude, to `2e-21 k0`. -/
theorem Mercator.ellipsoid_north (self : Mercator ℝ) (e : ℝ) (hm : self.model = .Ellipsoid e) (h0 : 0 ≤ e) (h1 : e < 1)
    (hk : self.k0 ≠ 0) (lam phi : ℝ) (h : |phi| < π / 2) :
    |(Mercator.fwd_unit self lam phi).2 / self.k0 - iso e phi| ≤ 2e-21 := by
  unfold Mercator.fwd_unit
  simp only [hm]
  num_goal
  rw [mul_div_cancel_left₀ _ hk, arsinh_tan h]
  have := shift_near h0 h1 phi
  rw [abs_sub_comm] at this
  unfold iso
  rwa [show artanh (sin phi) - e * Gen.projmath.atanh (e * sin phi) - (artanh (sin phi) - shift e phi) =
    shift e phi - e * Gen.projmath.atanh (e * sin phi) by ring]

/-- On the ellipsoid, when the inverse answers, the longitude is exact and the latitude is within the tolerance of its
Newton iteration, for `e ≤ 0.9` and up to `sinh ψ = 1e7` (`89.99999°`). -/
theorem Mercator.ellipsoid_round_trip (self : Mercator ℝ) (e : ℝ) (hm : self.model = .Ellipsoid e) (h0 : 0 ≤ e)
    (h1 : e ≤ 0.9) (hk : self.k0 ≠ 0) (lam phi lam' phi' : ℝ) (h : |phi| < π / 2)
    (hs : |Real.sinh ((Mercator.fwd_unit self lam phi).2 / self.k0)| ≤ 1e7)
    (ok : Mercator.inv_unit self (Mercator.fwd_unit self lam phi).1 (Mercator.fwd_unit self lam phi).2 =
      .ok (lam', phi')) :
    lam' = lam ∧ |phi' - phi| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |Real.sinh ((Mercator.fwd_unit self lam phi).2 / self.k0)| *
      (1 + exp (e * artanh e + 3e-21) / (1 - e ^ 2)) + 5e-21 / (1 - e ^ 2) := by
  have h1' : e < 1 := by norm_num at h1; linarith
  have hn := Mercator.ellipsoid_north self e hm h0 h1' hk lam phi h
  have hx : (Mercator.fwd_unit self lam phi).1 / self.k0 = lam := mul_div_cancel_left₀ _ hk
  generalize (Mercator.fwd_unit self lam phi).1 = x at *
  generalize (Mercator.fwd_unit self lam phi).2 = y at *
  unfold Mercator.inv_unit at ok
  simp only [hm] at ok
  num_at ok
  cases hr : sinhpsi2tanphi (Real.sinh (y / self.k0)) e with
  | error u => rw [hr] at ok; cases ok
  | ok r =>
    rw [hr] at ok
    simp only [Except.mapError, Except.ok.injEq, Prod.mk.injEq] at ok
    refine ⟨by rw [← ok.1, hx], ?_⟩
    rw [← ok.2]
    exact sinhpsi_close h0 h1' h (by rwa [arsinh_sinh]) (start_small h0 h1 hs) hr

end ProjModel.Gen.merc
