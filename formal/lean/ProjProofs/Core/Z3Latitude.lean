import ProjProofs.Core.Z3Frame
import ProjProofs.Core.Infinite

/-! # `+proj=geoc` and `+geoc` at every latitude, poles included

Both conversions are the identity in the last `1e-9` rad before the poles. Geographic to geocentric and back is exact everywhere
(`z2_wrap_geographic_there`). The other order is not, and this is by how much. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- `arctan` bends down: dividing before costs no more than dividing after. -/
theorem z3_arctan_div (y e : ℝ) (h0 : 0 < e) (h1 : e ≤ 1) (hy : 0 ≤ y) : arctan (y / e) ≤ arctan y / e := by
  have d (x : ℝ) : HasDerivAt (fun x => arctan x / e - arctan (x / e)) (1 / (1 + x ^ 2) / e - 1 / (1 + (x / e) ^ 2) * (1 / e)) x :=
    ((hasDerivAt_arctan x).div_const e).sub ((hasDerivAt_id' x).div_const e).arctan
  have m : Monotone fun x => arctan x / e - arctan (x / e) := by
    refine monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) fun x => ?_
    rw [(d x).deriv]
    have far : x ^ 2 ≤ (x / e) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg x, mul_le_mul h1 h1 h0.le zero_le_one]
    have : 1 / (1 + (x / e) ^ 2) ≤ 1 / (1 + x ^ 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_right this (one_div_pos.mpr h0).le
    rw [div_eq_mul_one_div _ e]; linarith
  have := m hy
  simp only [zero_div, arctan_zero, sub_zero] at this
  linarith

/-- How far apart the two latitudes of a tangent `T` are, by the distance of the geographic one to the pole. -/
theorem z3_latitudes_apart (T e : ℝ) (h0 : 0 < e) (h1 : e ≤ 1) (hT : 0 < T) :
    arctan T ≤ arctan (T / e) ∧ arctan (T / e) - arctan T ≤ (π / 2 - arctan (T / e)) * (1 / e - 1) := by
  have a := arctan_inv_of_pos hT
  have b := arctan_inv_of_pos (div_pos hT h0)
  have s := z3_arctan_div (T / e)⁻¹ e h0 h1 (by positivity)
  rw [show (T / e)⁻¹ / e = T⁻¹ by field_simp, a, b] at s
  refine ⟨arctan_mono (by rw [le_div_iff₀ h0]; nlinarith), ?_⟩
  have : (π / 2 - arctan (T / e)) / e = (π / 2 - arctan (T / e)) * (1 / e) := by ring
  rw [this] at s
  linarith

/-- Geocentric to geographic and back, for every latitude: within `1e-9 * (1 / (1 - e²) - 1)` rad, `6.8e-12` on WGS84. -/
theorem z3_geocentric_there (t e : ℝ) (h0 : 0 < e) (h1 : e ≤ 1) :
    |geographic_to_geocentric (geocentric_to_geographic t e) e - t| ≤ 1e-9 * (1 / e - 1) := by
  have hp := pi_gt_three
  have q : 0 ≤ 1 / e - 1 := by have : 1 ≤ 1 / e := by rw [le_div_iff₀ h0]; linarith
                               linarith
  by_cases safe : π / 2 - 1.0e-9 < |t| ∨ |arctan (tan t / e)| ≤ π / 2 - 1.0e-9
  · rw [(z2_wrap_geocentric_there t e h0 h1).2 safe, sub_self, abs_zero]
    positivity
  push Not at safe
  obtain ⟨near, far⟩ := safe
  have small : (1.0e-9 : ℝ) = 1e-9 := by norm_num
  have n := abs_le.mp near
  have tt : arctan (tan t) = t := arctan_tan (by norm_num at n; linarith) (by norm_num at n; linarith)
  have e1 : e ≠ 1 := by
    rintro rfl
    rw [div_one, tt] at far
    linarith
  have a : geocentric_to_geographic t e = arctan (tan t / e) := by
    simp only [geocentric_to_geographic, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, one_lit, e1, or_false, num_atan, num_div,
      num_tan, num_ofScientific]
    rw [if_neg (by push Not; exact ⟨n.2, n.1⟩)]
  have b : geographic_to_geocentric (arctan (tan t / e)) e = arctan (tan t / e) := by
    simp only [geographic_to_geocentric, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_ofScientific]
    rw [if_pos]
    left
    rcases lt_abs.mp far with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [a, b]
  have pos (T : ℝ) (hT : 0 < T) (fT : π / 2 - 1.0e-9 < arctan (T / e)) : |arctan (T / e) - arctan T| ≤ 1e-9 * (1 / e - 1) := by
    obtain ⟨lo, up⟩ := z3_latitudes_apart T e h0 h1 hT
    rw [abs_of_nonneg (by linarith)]
    exact up.trans (mul_le_mul_of_nonneg_right (by rw [small] at fT; linarith) q)
  conv_lhs => rw [← tt]
  rw [tt]
  rcases lt_trichotomy (tan t) 0 with s | s | s
  · have f' : π / 2 - 1.0e-9 < arctan (-tan t / e) := by
      rw [neg_div, arctan_neg]
      have : arctan (tan t / e) < 0 := by rw [← arctan_zero]; exact arctan_strictMono (div_neg_of_neg_of_pos s h0)
      rwa [abs_of_neg this] at far
    have := pos (-tan t) (by linarith) f'
    rw [neg_div, arctan_neg, arctan_neg, tt, ← abs_neg] at this
    convert this using 2; ring
  · rw [s, zero_div, arctan_zero, abs_zero] at far
    norm_num at far; linarith
  · have f' : π / 2 - 1.0e-9 < arctan (tan t / e) := by
      have : 0 < arctan (tan t / e) := arctan_pos.mpr (div_pos s h0)
      rwa [abs_of_pos this] at far
    have := pos (tan t) s f'
    rwa [tt] at this

/-- Both orders, for every latitude, on any ellipsoid with `e² ≤ 1/100`: exact one way, within `1.02e-11` rad the other. -/
theorem z3_latitude_earth (t e : ℝ) (h0 : 99 / 100 ≤ e) (h1 : e ≤ 1) :
    geocentric_to_geographic (geographic_to_geocentric t e) e = t ∧
      |geographic_to_geocentric (geocentric_to_geographic t e) e - t| ≤ 1.02e-11 := by
  have p : 0 < e := by linarith
  refine ⟨z2_wrap_geographic_there t e p h1, (z3_geocentric_there t e p h1).trans ?_⟩
  have : 1 / e ≤ 100 / 99 := by rw [div_le_div_iff₀ p (by norm_num)]; linarith
  have : 1 / e - 1 ≤ 1 / 99 := by linarith
  exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)

/-- So with `+geoc` the latitude of any step between the poles comes back that near, and itself without `+geoc`. -/
theorem z3_back_latitude_sharp (f : Frame ℝ) (s : ℝ) (c d : Coord ℝ) (b : Z3Back f s c d) (h0 : 0 < f.factor_one_es)
    (h1 : f.factor_one_es ≤ 1) (hy : |c.y| ≤ π / 2) :
    (f.geoc = false → d.y = c.y) ∧ |d.y - c.y| ≤ 1e-9 * (1 / f.factor_one_es - 1) := by
  obtain ⟨t, ht, e⟩ := b.lat
  rw [latitude_gate_ok c.y hy] at ht
  cases ht
  have z := z3_geocentric_there c.y f.factor_one_es h0 h1
  unfold z2_wrap_lat_out z2_wrap_lat_in at e
  by_cases g : f.geoc = true
  · simp only [g, if_true] at e
    exact ⟨fun h => absurd (g.symm.trans h) (by simp), by rw [e]; exact z⟩
  · simp only [g, if_false, Bool.false_eq_true] at e
    exact ⟨fun _ => e, by rw [e, sub_self, abs_zero]; exact (abs_nonneg _).trans z⟩

/-- The forward of an inverse: when the point does not come back itself, its longitude was less than `1e-12` rad inside the edge of the turn
that the step writes, or beyond it. With a wrap, what comes back is in the turn of the wrap. -/
theorem z3_forth_edge (f : Frame ℝ) (s : ℝ) (q r : Coord ℝ) (h : Z2WrapForth f s q r) : r = q ∨
    (∃ k : ℤ, k ≠ 0 ∧ r = { q with x := q.x + 2 * π * k }) ∧
      ((∃ w, f.lon_wrap = some w ∧ π - 1.0e-12 ≤ |q.x - w| ∧ |r.x - w| < π + 1.0e-12) ∨
        (f.lon_wrap = none ∧ f.over = false ∧ π - 1.0e-12 ≤ |q.x - s|)) := by
  by_cases same : r = q
  · exact Or.inl same
  right
  obtain ⟨k, hk⟩ := h.turns
  refine ⟨⟨k, fun h0 => same (by rw [hk, h0]; simp), hk⟩, ?_⟩
  by_contra no
  push Not at no
  refine same (h.exact ⟨fun w hw => ?_, fun hw => ?_⟩)
  · by_contra far
    exact absurd (h.turn w hw) (not_lt.mpr (no.1 w hw (not_lt.mp far)))
  · by_contra far
    push Not at far
    exact absurd (no.2 hw (by simpa using far.1)) (not_lt.mpr far.2)

/-- `+inv +proj=geoc` and back, in its frame: every latitude between the poles and every longitude (with `+over`, one that is within 10 rad once
`+pm` and `+lon_0` are added). Both ways answer; longitude, height and time come back as `Z2WrapForth` says, the latitude within
`1e-9 * (1 / (1 - e²) - 1)` rad. -/
theorem z3_geoc_forth (self : Gen.projections.spheroid.Geoc ℝ) (q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vfr_meter * self.frame.vto_meter = 1) (e0 : 0 < self.frame.factor_one_es) (e1 : self.frame.factor_one_es ≤ 1)
    (o0 : 0 < self.frame.earth.one_es) (o1 : self.frame.earth.one_es ≤ 1)
    (hy : |q.y| ≤ π / 2) (hx : self.frame.over = true → |q.x + self.frame.from_greenwich + self.frame.lam0| ≤ 10) :
    ∃ c r, self.inverse q = .ok c ∧ self.forward c = .ok r ∧ Z2WrapForth self.frame 0 q { r with y := q.y } ∧
      r.y = geographic_to_geocentric (geocentric_to_geographic q.y self.frame.earth.one_es) self.frame.earth.one_es ∧
      |r.y - q.y| ≤ 1e-9 * (1 / self.frame.earth.one_es - 1) := by
  have hy' : |geocentric_to_geographic q.y self.frame.earth.one_es| ≤ π / 2 := by
    unfold geocentric_to_geographic
    simp only []
    split_ifs
    · exact hy
    · exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
  obtain ⟨c, r, h1, h2, h3, -⟩ := z2_wrap_geoc_forth self q hr hv e0 e1 o0 o1 hy hx
  have ry : r.y = geographic_to_geocentric (geocentric_to_geographic q.y self.frame.earth.one_es) self.frame.earth.one_es := by
    obtain ⟨k, hk, -⟩ := z2_wrap_frame_forth self.frame q.x (geocentric_to_geographic q.y self.frame.earth.one_es) hr e0 e1 hy' hx
    have ic : self.inverse q = .ok ⟨(finish_angular self.frame q.x (geocentric_to_geographic q.y self.frame.earth.one_es)).1,
        (finish_angular self.frame q.x (geocentric_to_geographic q.y self.frame.earth.one_es)).2,
        self.frame.vto_meter * q.z - self.frame.z0, q.t⟩ := by
      unfold Gen.projections.spheroid.Geoc.inverse finish_angular
      simp only [num_isNan, Bool.false_eq_true, or_self, if_false]
      by_cases h1 : self.frame.over = true <;> by_cases h2 : self.frame.geoc = true <;>
        simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> rfl
    rw [ic] at h1
    cases h1
    unfold Gen.projections.spheroid.Geoc.forward at h2
    simp only [num_isNan, Bool.false_eq_true, or_self, if_false, hk, bind, Except.bind, pure, Except.pure] at h2
    cases h2
    rfl
  exact ⟨c, r, h1, h2, h3, ry, by rw [ry]; exact z3_geocentric_there q.y _ o0 o1⟩

end ProjModel
