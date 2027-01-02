import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.tmerc.s00
import ProjModel.Gen.tmerc_approx.s01

/-! # `tmerc`, `tmerc_approx`: what the constructors accept and store -/

namespace ProjModel.Gen

open Real LemmasB

set_option linter.all false

/-- `try_new` accepts exactly a non-zero scale, and converts its two angles to radians. -/
theorem tmerc.try_new_iff (ell : ellipsoid.Ellipsoid ℝ) (lon0 lat0 k0 x0 y0 : ℝ) (t : tmerc.Tmerc ℝ) :
    tmerc.Tmerc.try_new ell lon0 lat0 k0 x0 y0 = .ok t ↔
      k0 ≠ 0 ∧ t = tmerc.Tmerc.from_radians ell (Rs.toRadians lon0) (Rs.toRadians lat0) k0 x0 y0 := by
  unfold tmerc.Tmerc.try_new
  num_goal
  by_cases hk : k0 = 0
  · have z : (0.0 : ℝ) = 0 := by norm_num
    simp only [z, hk]
    simp [Except.bind]
  · have z : (0.0 : ℝ) = 0 := by norm_num
    simp only [z, if_neg hk]
    constructor
    · intro h; cases h; exact ⟨hk, rfl⟩
    · rintro ⟨-, rfl⟩; rfl

/-- The approximate transverse Mercator accepts exactly a positive scale. -/
theorem tmerc_approx.try_new_iff (ell : ellipsoid.Ellipsoid ℝ) (lon0 lat0 k0 x0 y0 : ℝ)
    (t : tmerc_approx.ApproxTmerc ℝ) :
    tmerc_approx.ApproxTmerc.try_new ell lon0 lat0 k0 x0 y0 = .ok t ↔
      0 < k0 ∧ t = tmerc_approx.ApproxTmerc.from_radians ell (Rs.toRadians lon0) (Rs.toRadians lat0) k0 x0 y0 := by
  unfold tmerc_approx.ApproxTmerc.try_new
  num_goal
  have z : (0.0 : ℝ) = 0 := by norm_num
  by_cases hk : k0 ≤ 0
  · simp only [z, if_pos hk]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; exact absurd h (not_lt.2 hk)
  · simp only [z, if_neg hk]
    constructor
    · intro h; cases h; exact ⟨not_le.1 hk, rfl⟩
    · rintro ⟨-, rfl⟩; rfl

/-- A UTM zone has its false origin at 500 km east, and at 0 north of the equator, 10 000 km south of it. -/
theorem tmerc.utm_constants (zone : tmerc.UtmZone) (h : tmerc.Hemisphere) (ell : ellipsoid.Ellipsoid ℝ)
    (t : tmerc.Tmerc ℝ) (ok : tmerc.Tmerc.utm zone h ell = .ok t) :
    t.x0 = 500000 ∧ t.y0 = (if h = .North then 0 else 10000000) := by
  unfold tmerc.Tmerc.utm at ok
  cases ok
  refine ⟨?_, ?_⟩
  · show (500000.0 : ℝ) = 500000
    norm_num
  · cases h
    · show (0.0 : ℝ) = 0
      norm_num
    · show (10000000.0 : ℝ) = 10000000
      norm_num

/-- The exact transverse Mercator refuses as invalid every latitude beyond 90 degrees plus `1e-12` rad. -/
theorem tmerc.latitude_refused (self : tmerc.Tmerc ℝ) (lon lat : ℝ) (h : π / 2 + 1.0e-12 < |lat|) :
    tmerc.Tmerc.forward_rad self lon lat = .error error.ProjectionError.InvalidLatitude := by
  unfold tmerc.Tmerc.forward_rad
  num_goal
  simp only [if_pos h, not_true_eq_false, false_or]

end ProjModel.Gen
