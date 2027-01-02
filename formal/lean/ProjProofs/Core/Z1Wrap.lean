import ProjProofs.Core.Frame
import ProjProofs.Projections.Spheroid
import ProjModel.Gen.projections.affine.s02
import ProjModel.Gen.projections.spheroid.s02
import ProjModel.Gen.projections.conversions.s02

/-! # `+lon_wrap`: what the steps that write longitudes give back

A step moves the longitude it writes by whole turns, to the turn around `+lon_wrap`. Its inverse reduces the longitude it writes
to `(-π, π)`, so the point comes back whatever the wrap; `unitconvert` reduces nothing, so there the point comes back when its
longitude is in the turn of the wrap, and a whole number of turns away otherwise. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- With or without `+lon_wrap`, the longitude written is the one computed, whole turns away. -/
theorem z1_wrap_turns (w : Option ℝ) (l : ℝ) : ∃ k : ℤ, wrap_longitude w l = l + 2 * π * k := by
  cases w with
  | none => exact ⟨0, by simp [wrap_longitude]⟩
  | some c =>
    obtain ⟨k, h⟩ := (wrap_longitude_spec c l).1
    exact ⟨-k, by rw [h]; push_cast; ring⟩

/-- In the turn of `+lon_wrap` nothing moves. -/
theorem z1_wrap_inside (w : Option ℝ) (l : ℝ) (h : ∀ c, w = some c → |l - c| < π) : wrap_longitude w l = l := by
  cases w with
  | none => rfl
  | some c =>
    have e : wrap_longitude (some c) l = c + angle.adjlon (l - c) := by simp [wrap_longitude]
    rw [e, angle.adjlon_of_lt _ (h c rfl)]; ring

/-- Every place has a longitude in that turn, and only one: two that are both in it and whole turns apart are equal. -/
theorem z1_wrap_one_name (c a b : ℝ) (k : ℤ) (ha : |a - c| < π) (hb : |b - c| < π) (h : a = b + 2 * π * k) : a = b := by
  have hp := pi_pos
  have d : |a - b| < 2 * π := by
    have := abs_sub_abs_le_abs_sub (a - c) (b - c)
    calc |a - b| = |(a - c) - (b - c)| := by ring_nf
      _ ≤ |a - c| + |b - c| := abs_sub _ _
      _ < 2 * π := by linarith
  have hk : |(k : ℝ)| < 1 := by
    rw [h, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at d
    nlinarith [abs_nonneg (k : ℝ)]
  have k0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk
    exact Int.abs_lt_one_iff.mp this
  rw [h, k0]; simp

/-- The way out of a frame, after any wrap: the longitude that came in, without `+over`. -/
theorem z1_leave_frame (f : Frame ℝ) (x : ℝ) (k : ℤ) (ho : f.over = false) (h : |x| < π - 1.0e-12) :
    angle.adjlon (angle.adjlon (x - f.from_greenwich - f.lam0) + 2 * π * k + f.from_greenwich + f.lam0) = x := by
  obtain ⟨j, hj⟩ := angle.adjlon_congr (x - f.from_greenwich - f.lam0)
  rw [hj, show x - f.from_greenwich - f.lam0 - 2 * π * j + 2 * π * k + f.from_greenwich + f.lam0 = x + 2 * π * ((k - j : ℤ) : ℝ) by
    push_cast; ring, angle.adjlon_add_turns x _ h]

/-- `geogoffset` as built, with any `+lon_wrap`: its inverse gives the point back. -/
theorem z1_geogoffset_round_trip (p : Params) (f : Frame ℝ) (a : Gen.projections.affine.Affine ℝ)
    (ha : a.angular = true) (hf : a.frame = f) (hfw : a.forward = .identity) (hrv : a.reverse = some .identity) (ht : a.off.t = 0)
    (c q : Coord ℝ) (hr : f.prepare = .Run) (hg : f.geoc = false) (hv : f.vto_meter * f.vfr_meter = 1) (ho : f.over = false)
    (h1 : |c.x| < π - 1.0e-12) (h2 : |c.y| ≤ π / 2) (ok : a.forward' c = .ok q) : a.inverse q = .ok c := by
  obtain ⟨x, y, z, t⟩ := c
  simp only at h1 h2
  have h1' : |x| < π := by norm_num at h1; linarith
  have hp := prepare_forward_ok f x y hr hg h1'.le h2
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  obtain ⟨k, hk⟩ := z1_wrap_turns f.lon_wrap (a.off.x + angle.adjlon (x - f.from_greenwich - f.lam0))
  unfold Gen.projections.affine.Affine.forward' Gen.projections.affine.Affine.forward_angular Gen.projections.affine.Affine.forward_raw at ok
  simp only [ha, if_true, hf, hp, ho, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure,
    Gen.projections.affine.apply_forward, hfw, Gen.projections.affine.Coeffs.identity, num_add, num_mul, zl, ol, ht, zero_mul, add_zero,
    zero_add, one_mul, hk] at ok
  cases ok
  unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw
    Gen.projections.affine.finish_angular
  simp only [ha, if_true, hrv, hf, Gen.projections.affine.apply_reverse, Gen.projections.affine.Coeffs.identity, num_add, num_sub, num_mul,
    zl, ol, ht, zero_mul, add_zero, zero_add, one_mul, sub_zero, add_sub_cancel_left, add_sub_cancel_right, ← mul_assoc, hv, ho, hg,
    bind, Except.bind, pure, Except.pure, id_run, id_pure, Bool.false_eq_true, if_false, not_false_eq_true]
  rw [show a.off.x + angle.adjlon (x - f.from_greenwich - f.lam0) + 2 * π * k - a.off.x + f.from_greenwich + f.lam0 =
    angle.adjlon (x - f.from_greenwich - f.lam0) + 2 * π * k + f.from_greenwich + f.lam0 by ring, z1_leave_frame f x k ho h1]

/-- `geoc` with any `+lon_wrap`: the whole point comes back. -/
theorem z1_geoc_round_trip (self : Gen.projections.spheroid.Geoc ℝ) (c q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hg : self.frame.geoc = false) (hv : self.frame.vto_meter * self.frame.vfr_meter = 1) (ho : self.frame.over = false)
    (he : 0 < self.frame.earth.one_es) (h1 : |c.x| < π - 1.0e-12) (h2 : |c.y| ≤ π / 2 - 1.0e-9)
    (h3 : |arctan (self.frame.earth.one_es * tan c.y)| ≤ π / 2 - 1.0e-9)
    (ok : self.forward c = .ok q) : self.inverse q = .ok c := by
  obtain ⟨x, y, z, t⟩ := c
  dsimp only at h1 h2 h3
  have h1' : |x| < π := by norm_num at h1; linarith
  have hp := prepare_forward_ok self.frame x y hr hg h1'.le (le_trans h2 (by norm_num))
  have hlat := Gen.projections.spheroid.latitude_round_trip y self.frame.earth.one_es he h2 h3
  obtain ⟨k, hk⟩ := z1_wrap_turns self.frame.lon_wrap (angle.adjlon (x - self.frame.from_greenwich - self.frame.lam0))
  unfold Gen.projections.spheroid.Geoc.forward at ok
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, hp, ho, hk, bind, Except.bind, pure, Except.pure, num_mul, num_add] at ok
  cases ok
  unfold Gen.projections.spheroid.Geoc.inverse
  have hz : self.frame.vto_meter * (self.frame.vfr_meter * (z + self.frame.z0)) - self.frame.z0 = z := by
    rw [← mul_assoc, hv, one_mul, add_sub_cancel_right]
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, hg, ho, num_add, num_mul, num_sub, id_run, id_pure, hlat, hz,
    not_false_eq_true, if_true, bind, Except.bind, pure, Except.pure, z1_leave_frame self.frame x k ho h1]

/-- `unitconvert` with any `+lon_wrap`: only the longitude can come back changed, by whole turns of its unit, and it comes back
itself when it was in the turn of `+lon_wrap`. -/
theorem z1_unitconvert_round_trip (self : Gen.projections.conversions.UnitConvert ℝ) (c q : Coord ℝ) (hxy : self.xy_factor ≠ 0)
    (hz : self.z_factor ≠ 0) (ti : self.t_in = none) (tu : self.t_out = none)
    (hr : self.right = .Radians → self.vfr_meter = 1 ∧ self.z0 = 0) (hl : self.left ≠ .Radians) (hq : self.forward c = .ok q) :
    ∃ k : ℤ, self.inverse q = .ok { c with x := c.x + 2 * π / self.xy_factor * k } ∧
      ((∀ w, self.lon_wrap = some w → |c.x * self.xy_factor - w| < π) → self.inverse q = .ok c) := by
  obtain ⟨x, y, z, t⟩ := c
  have e2 (a : ℝ) : a * self.z_factor * (1 / self.z_factor) = a := by field_simp
  have e1 (a : ℝ) : a * self.xy_factor * (1 / self.xy_factor) = a := by field_simp
  by_cases h : self.right = .Radians
  · obtain ⟨k, hk⟩ := z1_wrap_turns self.lon_wrap (x * self.xy_factor)
    have hf : self.forward ⟨x, y, z, t⟩ = .ok ⟨wrap_longitude self.lon_wrap (x * self.xy_factor), y * self.xy_factor, z * self.z_factor, t⟩ := by
      unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
        Gen.projections.conversions.convert_time
      simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure, h, if_true, (hr h).1, (hr h).2, add_zero, one_mul]
    have inv (l : ℝ) : self.inverse ⟨l, y * self.xy_factor, z * self.z_factor, t⟩ = .ok ⟨l * (1 / self.xy_factor), y, z, t⟩ := by
      unfold Gen.projections.conversions.UnitConvert.inverse Gen.projections.conversions.UnitConvert.convert
        Gen.projections.conversions.convert_time_inverse Gen.projections.conversions.convert_time
      simp only [num_isFinite, bind, Except.bind, pure, Except.pure, not_true_eq_false, if_false, ti, tu, num_mul, num_add, num_div, id_run, id_pure, num_ofScientific, one_lit, e1, e2, hl, if_false]
    rw [hf] at hq
    cases hq
    refine ⟨k, ?_, fun inside => ?_⟩
    · rw [inv, hk]
      congr 2
      field_simp
    · rw [inv, z1_wrap_inside _ _ inside, e1]
  · have hf : self.forward ⟨x, y, z, t⟩ = .ok ⟨x * self.xy_factor, y * self.xy_factor, z * self.z_factor, t⟩ := by
      unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
        Gen.projections.conversions.convert_time
      simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure, h, if_false]
    rw [hf] at hq
    cases hq
    have back : self.inverse ⟨x * self.xy_factor, y * self.xy_factor, z * self.z_factor, t⟩ = .ok ⟨x, y, z, t⟩ := by
      unfold Gen.projections.conversions.UnitConvert.inverse Gen.projections.conversions.UnitConvert.convert
        Gen.projections.conversions.convert_time_inverse Gen.projections.conversions.convert_time
      simp only [num_isFinite, bind, Except.bind, pure, Except.pure, not_true_eq_false, if_false, ti, tu, num_mul, num_add, num_div, id_run, id_pure, num_ofScientific, one_lit, e1, e2, hl, if_false]
    exact ⟨0, by simpa using back, fun _ => back⟩

end ProjModel
