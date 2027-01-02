import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.merc.s00

/-! # `merc`: the constructors, Web Mercator, and the unwrapped variants -/

namespace ProjModel.Gen.merc

open Real LemmasB

set_option linter.all false

/-- `try_sphere` accepts exactly a positive radius with a non-zero scale, and stores the meridian in radians. -/
theorem try_sphere_iff (radius lon0 k0 x0 y0 : ℝ) (m : Mercator ℝ) :
    Mercator.try_sphere radius lon0 k0 x0 y0 = .ok m ↔
      0 < radius ∧ k0 ≠ 0 ∧
        m = { a := radius, k0 := k0, lam0 := Rs.toRadians lon0, x0 := x0, y0 := y0, model := Model.Sphere } := by
  unfold Mercator.try_sphere
  num_goal
  have all : (#[lon0, x0, y0].all fun _ => true) = true := by simp
  by_cases hr : radius ≤ 0
  · rw [if_pos hr]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; exact absurd h (not_lt.2 hr)
  by_cases hk : k0 = 0
  · rw [if_neg hr]
    simp only [all, not_true_eq_false, if_false, if_pos hk]
    constructor
    · intro h; cases h
    · rintro ⟨-, h, -⟩; exact absurd hk h
  rw [if_neg hr]
  simp only [all, not_true_eq_false, if_false, if_neg hk]
  constructor
  · intro h; cases h; exact ⟨not_le.1 hr, hk, rfl⟩
  · rintro ⟨-, -, rfl⟩; rfl

/-- `try_ellipsoid` accepts exactly a non-zero scale, and takes the semi-major axis and eccentricity of the
ellipsoid. -/
theorem try_ellipsoid_iff (ell : ellipsoid.Ellipsoid ℝ) (lon0 k0 x0 y0 : ℝ) (m : Mercator ℝ) :
    Mercator.try_ellipsoid ell lon0 k0 x0 y0 = .ok m ↔
      k0 ≠ 0 ∧
        m = { a := ell.a, k0 := k0, lam0 := Rs.toRadians lon0, x0 := x0, y0 := y0,
              model := Model.Ellipsoid ell.e } := by
  unfold Mercator.try_ellipsoid
  num_goal
  have all : (#[lon0, x0, y0].all fun _ => true) = true := by simp
  simp only [all, not_true_eq_false, if_false]
  by_cases hk : k0 = 0
  · rw [if_pos hk]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; exact absurd hk h
  rw [if_neg hk]
  constructor
  · intro h; cases h; exact ⟨hk, rfl⟩
  · rintro ⟨-, rfl⟩; rfl

/-- On a sphere `project` answers the textbook Mercator formula. -/
theorem project_sphere (m : Mercator ℝ) (hm : m.model = .Sphere) (lam phi : ℝ) (h : |phi| ≤ π / 2) :
    Mercator.project m lam phi =
      .ok ⟨m.a * (m.k0 * lam) + m.x0, m.a * (m.k0 * arsinh (tan phi)) + m.y0⟩ := by
  have big : ¬ (π / 2 + 1.0e-12 < |phi|) := by
    have : (0 : ℝ) < 1.0e-12 := by norm_num
    exact not_lt.2 (by linarith)
  unfold Mercator.project Mercator.fwd_unit
  num_goal
  simp only [if_neg big, not_true_eq_false, false_or, if_false, hm, LotA.clampF_eq h]

/-- Sphere, without wrapping the longitude: `inverse_over` undoes `forward_rad_over` for every longitude, however far
from the central meridian. -/
theorem sphere_round_trip_any_lon (m : Mercator ℝ) (hm : m.model = .Sphere) (ha : m.a ≠ 0) (hk : m.k0 ≠ 0)
    (lon lat : ℝ) (h : |lat| < π / 2) :
    (Mercator.forward_rad_over m lon lat >>= Mercator.inverse_over m) =
      .ok ⟨Rs.toDegrees lon, Rs.toDegrees lat⟩ := by
  have f : Mercator.forward_rad_over m lon lat =
      .ok ⟨m.a * (m.k0 * (lon - m.lam0)) + m.x0, m.a * (m.k0 * arsinh (tan lat)) + m.y0⟩ := by
    unfold Mercator.forward_rad_over
    num_goal
    exact project_sphere m hm _ _ h.le
  rw [f]
  have ex : (m.a * (m.k0 * (lon - m.lam0)) + m.x0 - m.x0) / m.a = m.k0 * (lon - m.lam0) := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
  have ey : (m.a * (m.k0 * arsinh (tan lat)) + m.y0 - m.y0) / m.a = m.k0 * arsinh (tan lat) := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
  have lat' := abs_lt.1 h
  have back : arctan (sinh (arsinh (tan lat))) = lat := by rw [sinh_arsinh, arctan_tan lat'.1 lat'.2]
  have inv : Mercator.inv_unit m (m.k0 * (lon - m.lam0)) (m.k0 * arsinh (tan lat)) = .ok (lon - m.lam0, lat) := by
    unfold Mercator.inv_unit
    num_goal
    simp only [hm, mul_div_cancel_left₀ _ hk, back]
  have fin : coord.Projected.is_finite
      (⟨m.a * (m.k0 * (lon - m.lam0)) + m.x0, m.a * (m.k0 * arsinh (tan lat)) + m.y0⟩ : coord.Projected ℝ) = true := by
    unfold coord.Projected.is_finite
    num_goal
    simp
  show Mercator.inverse_over m _ = _
  unfold Mercator.inverse_over
  num_goal
  simp only [fin, not_true_eq_false, if_false, ex, ey, inv, sub_add_cancel]

/-- Web Mercator is the sphere of radius 6378137 m: `R λ`, `R arsinh(tan φ)`, from longitudes and latitudes in
degrees. -/
theorem web_forward (lon lat : ℝ) (hlon : |Rs.toRadians lon| ≤ π) (hlat : |Rs.toRadians lat| < π / 2) :
    Mercator.forward Mercator.web lon lat =
      .ok ⟨6378137 * Rs.toRadians lon, 6378137 * arsinh (tan (Rs.toRadians lat))⟩ := by
  have z : angle.adjlon (angle.adjlon (Rs.toRadians lon) - (Mercator.web : Mercator ℝ).lam0) = Rs.toRadians lon := by
    have l0 : (Mercator.web : Mercator ℝ).lam0 = 0 := by show (0.0 : ℝ) = 0; norm_num
    rw [l0, sub_zero, adjlon_id hlon, adjlon_id hlon]
  unfold Mercator.forward Mercator.forward_rad
  num_goal
  rw [z, project_sphere _ rfl _ _ hlat.le]
  have ea : (Mercator.web : Mercator ℝ).a = 6378137 := by show (6378137.0 : ℝ) = 6378137; norm_num
  have ek : (Mercator.web : Mercator ℝ).k0 = 1 := by show (1.0 : ℝ) = 1; norm_num
  have ex : (Mercator.web : Mercator ℝ).x0 = 0 := by show (0.0 : ℝ) = 0; norm_num
  have ey : (Mercator.web : Mercator ℝ).y0 = 0 := by show (0.0 : ℝ) = 0; norm_num
  rw [ea, ek, ex, ey]
  simp only [one_mul, add_zero]

end ProjModel.Gen.merc
