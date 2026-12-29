import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.affine.s02

/-! # What `affine`, `geogoffset` and `vertoffset` put in their structures, and the `geogoffset` round trip -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.affine

open LotC

/-- A built `affine` is linear in raw units and its inverse is the one computed from its own matrix. -/
theorem affine_from_spec (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (a : Affine ℝ) (h : affine_from p f = .ok a) :
    a.reverse = inverse_coeffs a.forward ∧ a.angular = false ∧ a.frame = f := by
  unfold affine_from at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h; · cases h)
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- `geogoffset`: identity matrix both ways, shifts in arcseconds turned into radians, height in metres. -/
theorem geogoffset_from_spec (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (a : Affine ℝ) (h : geogoffset_from p f = .ok a) :
    a.angular = true ∧ a.frame = f ∧ a.forward = Coeffs.identity ∧ a.reverse = some Coeffs.identity ∧ a.off.t = 0 ∧
      ∃ dlon dlat dh : ℝ, term p "dlon" = .ok dlon ∧ term p "dlat" = .ok dlat ∧ term p "dh" = .ok dh ∧
        a.off.x = dlon * ARCSEC_TO_RAD ∧ a.off.y = dlat * ARCSEC_TO_RAD ∧ a.off.z = dh := by
  unfold geogoffset_from at h
  cases h1 : term (α := ℝ) p "dlon" with
  | error e => simp [h1, bind, Except.bind] at h
  | ok x =>
  cases h2 : term (α := ℝ) p "dlat" with
  | error e => simp [h1, h2, bind, Except.bind] at h
  | ok y =>
  cases h3 : term (α := ℝ) p "dh" with
  | error e => simp [h1, h2, h3, bind, Except.bind] at h
  | ok z =>
  simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, by norm_num, x, y, z, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A built `geogoffset` without `+lon_wrap` gives the point back, for any central meridian, prime meridian and vertical unit. -/
theorem geogoffset_round_trip (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (a : Affine ℝ)
    (built : geogoffset_from p f = .ok a) (c q : Gen.engine.Coord ℝ) (hr : f.prepare = .Run) (hg : f.geoc = false)
    (hv : f.vto_meter * f.vfr_meter = 1) (hw : f.lon_wrap = none)
    (h1 : |c.x| < Real.pi - 1.0e-12) (h2 : |c.y| ≤ Real.pi / 2)
    (ok : a.forward' c = .ok q) : a.inverse q = .ok c := by
  obtain ⟨ha, hf, hfw, hrv, ht, -, -, -, -, -, -, -, -, -⟩ := geogoffset_from_spec p f a built
  obtain ⟨x, y, z, t⟩ := c
  simp only at h1 h2
  have h1' : |x| < Real.pi := by norm_num at h1; linarith
  have hgate : Gen.engine.latitude_gate y = .ok y := by
    unfold Gen.engine.latitude_gate
    simp only [num_abs, fracPi2_real, num_le]
    rw [if_pos h2]; rfl
  have hp : Gen.engine.prepare_forward f x y =
      .ok (if f.over then x - f.from_greenwich - f.lam0 else angle.adjlon (x - f.from_greenwich - f.lam0), y) := by
    unfold Gen.engine.prepare_forward
    simp only [hgate, num_isFinite, not_true, or_self, if_false, num_abs, num_pi, num_gt, not_lt.mpr h1'.le, hg, hr,
      reduceCtorEq, num_sub, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
    cases f.over <;> simp
  have hback : finish_angular f (if f.over then x - f.from_greenwich - f.lam0
      else angle.adjlon (x - f.from_greenwich - f.lam0)) y = (x, y) := by
    unfold finish_angular
    simp only [hg, Bool.false_eq_true, if_false, num_add, id_run, id_pure]
    cases f.over
    · simp only [Bool.false_eq_true, if_false, not_false_eq_true, if_true]
      obtain ⟨k, hk⟩ := angle.adjlon_congr (x - f.from_greenwich - f.lam0)
      rw [hk, show x - f.from_greenwich - f.lam0 - 2 * Real.pi * k + f.from_greenwich + f.lam0 =
        x + 2 * Real.pi * (-k : ℤ) by push_cast; ring, angle.adjlon_add_turns x _ h1]
    · simp; ring
  have w (l : ℝ) : engine.wrap_longitude f.lon_wrap l = l := by rw [hw]; rfl
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  unfold Affine.forward' Affine.forward_angular Affine.forward_raw at ok
  simp only [ha, if_true, hf, hp, w, bind, Except.bind, pure, Except.pure,
    apply_forward, hfw, Coeffs.identity, num_add, num_mul, zl, ol, ht, zero_mul, add_zero, zero_add, one_mul] at ok
  cases ok
  unfold Affine.inverse Affine.inverse_angular Affine.inverse_raw
  simp only [ha, if_true, hrv, hf, apply_reverse, Coeffs.identity, num_add,
    num_sub, num_mul, zl, ol, ht, zero_mul, add_zero, zero_add, one_mul, sub_zero, add_sub_cancel_left,
    add_sub_cancel_right, ← mul_assoc, hv, bind, Except.bind, pure, Except.pure]
  rw [hback]

/-- `vertoffset` slopes its plane with the two radii of curvature of the ellipsoid at `+lat_0`. -/
theorem vertoffset_from_spec (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (v : VertOffset ℝ)
    (h : vertoffset_from p f = .ok v) :
    let w := 1 - f.earth.es' * Real.sin f.phi0 * Real.sin f.phi0
    v.frame = f ∧ v.rho0 = f.earth.a' * f.earth.one_es / (w * √w) ∧ v.nu0 = f.earth.a' / √w ∧
      ∃ slon slat dh : ℝ, term p "slope_lon" = .ok slon ∧ term p "slope_lat" = .ok slat ∧ term p "dh" = .ok dh ∧
        v.slope_lon = slon * ARCSEC_TO_RAD ∧ v.slope_lat = slat * ARCSEC_TO_RAD ∧ v.zoff = dh := by
  have ol : (1.0 : ℝ) = 1 := by norm_num
  unfold vertoffset_from at h
  cases h1 : term (α := ℝ) p "slope_lon" with
  | error e => simp [h1, bind, Except.bind] at h
  | ok x =>
  cases h2 : term (α := ℝ) p "slope_lat" with
  | error e => simp [h1, h2, bind, Except.bind] at h
  | ok y =>
  cases h3 : term (α := ℝ) p "dh" with
  | error e => simp [h1, h2, h3, bind, Except.bind] at h
  | ok z =>
  simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨rfl, ?_, ?_, x, y, z, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp only [num_sin, num_sqrt, num_sub, num_mul, num_div, ol]

end ProjModel.Gen.projections.affine
