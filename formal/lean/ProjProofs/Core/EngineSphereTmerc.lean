import ProjProofs.Core.Infinite
import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjProofs.Core.Frame
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s03

/-! # The spherical transverse Mercator written in `engine.rs` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine

open LotC

private theorem clamp_id (x lo hi : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) : Rs.clampF x lo hi = x := by
  unfold Rs.clampF
  simp [num_lt, num_gt, not_lt.mpr h1, not_lt.mpr h2]

/-- The points refused are exactly those within `1e-10` of the two singular points (`|cos φ sin λ| = 1`). -/
theorem sphere_tmerc_forward_refuses (s : SphereTmerc ℝ) (lon lat : ℝ) (h : |lat| ≤ Real.pi / 2) :
    (∃ e, sphere_tmerc_forward s lon lat = .error e) ↔
      |(|Real.cos lat * Real.sin (angle.adjlon (angle.adjlon lon - s.lam0))|) - 1| ≤ 1.0e-10 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold sphere_tmerc_forward
  simp only [fracPi2_real, num_neg, clamp_id lat _ _ h1 h2, num_cos, num_sin, num_mul, num_sub, num_abs, num_le, one_lit]
  split_ifs with hb
  · exact ⟨fun _ => hb, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨e, he⟩ => (by cases he), fun hc => absurd hc hb⟩

private theorem sinh_tenth : Real.sinh 0.1 ≤ 0.11 := by
  have h1 := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 0.1) (by rw [abs_of_pos] <;> norm_num))
  have h2 := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -0.1) (by rw [abs_neg, abs_of_pos] <;> norm_num))
  rw [Real.sinh_eq]
  norm_num at h1 h2 ⊢; linarith [h1.2, h2.1]

/-- Where `|g| ≥ 0.11` neither `fmath.asinh` nor the `sinh` of the way back uses its series. -/
private theorem series_free (g : ℝ) (h : 0.11 ≤ |g|) : Gen.fmath.asinh g = Real.arsinh g ∧ 0.1 ≤ |Real.arsinh g| := by
  constructor
  · unfold Gen.fmath.asinh Gen.fmath.SCALAR_SERIES_LIMIT
    simp only [num_abs, num_asinh]
    rw [ite_eq_right (by norm_num at h ⊢; linarith)]
  · have : Real.arsinh 0.11 ≤ Real.arsinh |g| := Real.arsinh_le_arsinh.mpr h
    have h2 : (0.1 : ℝ) ≤ Real.arsinh 0.11 := by
      rw [← Real.arsinh_sinh 0.1]; exact Real.arsinh_le_arsinh.mpr sinh_tenth
    rcases le_total 0 g with s | s
    · rw [abs_of_nonneg s] at this
      exact le_trans (le_trans h2 this) (le_abs_self _)
    · rw [abs_of_nonpos s, Real.arsinh_neg] at this
      exact le_trans (le_trans h2 this) (neg_le_abs _)

/-- The inverse gives the point back (longitude and latitude in degrees), for `a, k0 > 0`, away from the poles and from the
singular points, where `|cos φ sin λ| ≥ 0.11` (nearer to the central meridian `fmath` sums a series and the equality is
not exact). -/
theorem sphere_tmerc_round_trip (s : SphereTmerc ℝ) (lon lat : ℝ) (p : coord.Projected ℝ) (ha : 0 < s.a) (hk : 0 < s.k0)
    (hlon : |lon| < Real.pi - 1.0e-12) (hlat : |lat| < Real.pi / 2)
    (hx : 0.11 ≤ |Real.cos lat * Real.sin (angle.adjlon (lon - s.lam0))|) (ok : sphere_tmerc_forward s lon lat = .ok p) :
    sphere_tmerc_inverse s p = .ok ⟨Rs.toDegrees lon, Rs.toDegrees lat⟩ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hlat
  have hc := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hlon' : |lon| < Real.pi := by norm_num at hlon; linarith
  unfold sphere_tmerc_forward at ok
  simp only [fracPi2_real, num_neg, clamp_id lat _ _ h1.le h2.le, num_cos, num_sin, num_tan, num_mul, num_sub, num_add, num_div,
    num_abs, num_le, one_lit, num_atan2, angle.adjlon_of_lt lon hlon'] at ok
  obtain ⟨lam, hlam⟩ : ∃ l, l = angle.adjlon (lon - s.lam0) := ⟨_, rfl⟩
  rw [← hlam] at ok hx
  by_cases hb : |(|Real.cos lat * Real.sin lam|) - 1| ≤ 1.0e-10
  · rw [ite_eq_left hb] at ok; cases ok
  rw [ite_eq_right hb] at ok
  cases ok
  -- the distance to the two singular points
  have hb1 : |Real.cos lat * Real.sin lam| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have hb2 : |Real.cos lat * Real.sin lam| < 1 := by
    refine lt_of_le_of_ne hb1 fun h => hb ?_
    rw [h]; norm_num
  have hr2 : 0 < 1 - (Real.cos lat * Real.sin lam) ^ 2 := by
    have := abs_lt.mp hb2; nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - (Real.cos lat * Real.sin lam) ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hr2
  have hrr : r ^ 2 = 1 - (Real.cos lat * Real.sin lam) ^ 2 := by rw [hr]; exact Real.sq_sqrt hr2.le
  have s2 := Real.sin_sq_add_cos_sq lat
  have l2 := Real.sin_sq_add_cos_sq lam
  have hr3 : r ^ 2 = Real.sin lat ^ 2 + (Real.cos lat * Real.cos lam) ^ 2 := by
    rw [hrr]; linear_combination (-1 : ℝ) * s2 - Real.cos lat ^ 2 * l2
  have hy : Gen.fmath.hypot (Real.tan lat) (Real.cos lam) = r / Real.cos lat := by
    rw [LemmasB.fmath_hypot, show Real.tan lat ^ 2 + Real.cos lam ^ 2 = (r / Real.cos lat) ^ 2 by
      rw [Real.tan_eq_sin_div_cos, div_pow r, hr3]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have hg : Real.sin lam / Gen.fmath.hypot (Real.tan lat) (Real.cos lam) = Real.cos lat * Real.sin lam / r := by
    rw [hy]; field_simp
  obtain ⟨g, hgd⟩ : ∃ g, g = Real.cos lat * Real.sin lam / r := ⟨_, rfl⟩
  have hr1 : r ≤ 1 := by
    have : r ^ 2 ≤ 1 := by rw [hrr]; nlinarith [sq_nonneg (Real.cos lat * Real.sin lam)]
    nlinarith
  have hbig : 0.11 ≤ |g| := by
    rw [hgd, abs_div, abs_of_pos hr0, le_div_iff₀ hr0]
    nlinarith
  obtain ⟨hA, hS⟩ := series_free g hbig
  have hsinh : Gen.fmath.sinh (Real.arsinh g) = g := by
    unfold Gen.fmath.sinh Gen.fmath.SCALAR_SERIES_LIMIT
    simp only [num_abs, num_sinh]
    rw [ite_eq_right (not_lt.mpr hS), Real.sinh_arsinh]
  obtain ⟨A, hA'⟩ : ∃ A, A = Complex.arg ⟨Real.cos lat * Real.cos lam, Real.sin lat⟩ := ⟨_, rfl⟩
  have hn : ‖(⟨Real.cos lat * Real.cos lam, Real.sin lat⟩ : ℂ)‖ = r := by
    rw [Complex.norm_def, Complex.normSq_mk, show Real.cos lat * Real.cos lam * (Real.cos lat * Real.cos lam) +
      Real.sin lat * Real.sin lat = r ^ 2 by rw [hr3]; ring, Real.sqrt_sq hr0.le]
  have hz : (⟨Real.cos lat * Real.cos lam, Real.sin lat⟩ : ℂ) ≠ 0 := by
    rw [Ne, ← norm_eq_zero, hn]; exact hr0.ne'
  have hcA : Real.cos A = Real.cos lat / r * Real.cos lam := by rw [hA', Complex.cos_arg hz, hn]; ring
  have hsA : Real.sin A = Real.sin lat / r := by rw [hA', Complex.sin_arg, hn]
  have hge : (s.a * (s.k0 * Gen.fmath.asinh g) + s.x0 - s.x0) / s.a / s.k0 = Real.arsinh g := by
    rw [hA]; field_simp; ring
  have hde : s.phi0 + (s.a * (s.k0 * (A - s.phi0)) + s.y0 - s.y0) / s.a / s.k0 = A := by field_simp; ring
  have hcl : 0 < Real.cos lat / r := div_pos hc hr0
  have hhyp : Gen.fmath.hypot g (Real.cos A) = Real.cos lat / r := by
    rw [LemmasB.fmath_hypot, show g ^ 2 + Real.cos A ^ 2 = (Real.cos lat / r) ^ 2 by
      rw [hgd, hcA]; field_simp; linear_combination l2]
    exact Real.sqrt_sq hcl.le
  have hphi : Complex.arg ⟨Real.cos lat / r, Real.sin lat / r⟩ = lat := by
    have h := LotA.arg_polar (r := 1 / r) (t := lat) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rwa [show 1 / r * Real.cos lat = Real.cos lat / r by ring, show 1 / r * Real.sin lat = Real.sin lat / r by ring] at h
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Complex.arg ⟨Real.cos A, g⟩ = lam + 2 * Real.pi * m := by
    have h := Complex.arg_mul_cos_add_sin_mul_I_sub hcl lam
    have e : ((Real.cos lat / r : ℝ) : ℂ) * (Complex.cos lam + Complex.sin lam * Complex.I) = ⟨Real.cos A, g⟩ := by
      rw [hcA, hgd]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im] <;> ring
    rw [e] at h
    exact ⟨_, by linarith [h]⟩
  obtain ⟨k, hk'⟩ := angle.adjlon_congr (lon - s.lam0)
  have hfin : angle.adjlon (Complex.arg ⟨Real.cos A, g⟩ + s.lam0) = lon := by
    rw [hm, hlam, hk', show lon - s.lam0 - 2 * Real.pi * k + 2 * Real.pi * m + s.lam0 = lon + 2 * Real.pi * ((m - k : ℤ) : ℝ) by
      push_cast; ring, angle.adjlon_add_turns lon _ hlon]
  unfold sphere_tmerc_inverse
  simp only [num_sub, num_div, num_add, num_isInfinite, Bool.false_eq_true, if_false, num_cos, num_sin, num_atan2, ← hA']
  simp only [hg, ← hgd]
  simp only [hge, hsinh, hde, hhyp, hsA, hphi, hfin]
  rfl

/-- The whole step `+proj=tmerc` on a sphere as `engine.rs` builds it (`sphere_tmerc_step`): latitude gate, prime meridian, false
origin, units and height around the two functions above. -/
theorem sphere_tmerc_step_round_trip (f : Frame ℝ) (c d : Coord ℝ) (ha : 0 < f.earth.a) (hk : 0 < f.k0)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1)
    (hlon : |c.x - f.from_greenwich| < Real.pi - 1.0e-12) (hlat : |c.y| < Real.pi / 2)
    (hx : 0.11 ≤ |Real.cos c.y * Real.sin (angle.adjlon (c.x - f.from_greenwich - f.lam0))|)
    (ok : (sphere_tmerc_step f).forward c = .ok d) : (sphere_tmerc_step f).inverse d = .ok c := by
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  obtain ⟨s, hs⟩ : ∃ s : SphereTmerc ℝ, s = ⟨f.earth.a, f.k0, f.lam0, f.phi0, f.x0, f.y0⟩ := ⟨_, rfl⟩
  have ef : (sphere_tmerc_step f).forward c = NativeProjected.forward
      ⟨f, fun lon lat => sphere_tmerc_forward s lon lat, fun xy => sphere_tmerc_inverse s xy⟩ c := by rw [hs]; rfl
  have ei : (sphere_tmerc_step f).inverse d = NativeProjected.inverse
      ⟨f, fun lon lat => sphere_tmerc_forward s lon lat, fun xy => sphere_tmerc_inverse s xy⟩ d := by rw [hs]; rfl
  rw [ef] at ok
  rw [ei]
  unfold NativeProjected.forward at ok
  rw [ite_eq_right (by simp)] at ok
  rw [num_refuse_infinite_then, latitude_gate_ok c.y hlat.le] at ok
  change (Except.mapError TransformError.from_ProjectionError (sphere_tmerc_forward s (c.x - f.from_greenwich) c.y) >>= _) = _ at ok
  cases hf : sphere_tmerc_forward s (c.x - f.from_greenwich) c.y with
  | error e => rw [hf] at ok; cases ok
  | ok p =>
    rw [hf] at ok
    cases ok
    have back := sphere_tmerc_round_trip s (c.x - f.from_greenwich) c.y p (by rw [hs]; exact ha) (by rw [hs]; exact hk) hlon hlat
      (by rw [hs]; exact hx) hf
    have rad_deg : ∀ x : ℝ, Rs.toRadians (Rs.toDegrees x) = x := by
      intro x
      unfold Rs.toRadians Rs.toDegrees
      simp only [num_mul, num_div, num_pi]
      have := Real.pi_ne_zero
      field_simp
    unfold NativeProjected.inverse
    simp only [num_refuse_infinite_then, num_mul, ← mul_assoc f.to_meter f.fr_meter, hu', one_mul]
    rw [back]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    change Except.ok _ = _
    simp only [rad_deg, num_add, num_sub, num_mul, sub_add_cancel, hz]

end ProjModel.Gen.engine
