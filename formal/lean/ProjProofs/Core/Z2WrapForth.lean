import ProjProofs.Core.Z2WrapFrame
import ProjProofs.Projections.Z2WrapSteps

/-! # The other direction: the forward of an inverse, with `+lon_wrap`

A longitude in the turn that a step writes comes back itself; any other comes back in that turn. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- `prepare_forward` answers every longitude up to 10 rad and every latitude up to the poles. -/
theorem z2_wrap_prepare (f : Frame ℝ) (x y : ℝ) (hr : f.prepare = .Run) (hx : |x| ≤ 10) (hy : |y| ≤ π / 2) :
    ∃ lam, prepare_forward f x y = .ok (lam, z2_wrap_lat_in f y) := by
  have ten : ¬ (10.0 : ℝ) < |x| := by norm_num; exact hx
  unfold prepare_forward z2_wrap_lat_in
  simp only [latitude_gate_ok y hy, num_isFinite, not_true, or_self, if_false, hr, reduceCtorEq, num_abs, num_gt, num_pi, num_sub,
    num_ofScientific, ten, bind, Except.bind, pure, Except.pure]
  by_cases p : π < |x| <;> by_cases g : f.geoc = true <;> by_cases ho : f.over = true <;>
    simp only [p, g, ho, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> exact ⟨_, rfl⟩

/-- Out of a frame and in again: the longitude up to whole turns, none with `+over`; the latitude as it was, `+geoc` or not. -/
theorem z2_wrap_frame_forth (f : Frame ℝ) (l phi : ℝ) (hr : f.prepare = .Run) (e0 : 0 < f.factor_one_es) (e1 : f.factor_one_es ≤ 1)
    (hy : |phi| ≤ π / 2) (hx : f.over = true → |l + f.from_greenwich + f.lam0| ≤ 10) :
    ∃ k : ℤ, prepare_forward f (finish_angular f l phi).1 (finish_angular f l phi).2 = .ok (l + 2 * π * k, phi) ∧
      (f.over = true → k = 0) ∧ (f.over = false → |l + 2 * π * k| < π + 1.0e-12) := by
  obtain ⟨j, hj, j1, j2⟩ := z2_wrap_leave f (l + f.from_greenwich + f.lam0) phi 0
  rw [show l + f.from_greenwich + f.lam0 - f.from_greenwich - f.lam0 + 2 * π * ((0 : ℤ) : ℝ) = l by push_cast; ring] at hj
  have ten : |l + f.from_greenwich + f.lam0 + 2 * π * j| ≤ 10 := by
    cases ho : f.over
    · have := j2 ho
      have := pi_lt_four
      norm_num at *; linarith
    · rw [j1 ho]; simpa using hx ho
  have lat : |z2_wrap_lat_out f phi| ≤ π / 2 := by
    unfold z2_wrap_lat_out
    split_ifs
    · unfold geographic_to_geocentric
      simp only []
      split_ifs
      · exact hy
      · exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
    · exact hy
  have same : z2_wrap_lat_in f (z2_wrap_lat_out f phi) = phi := by
    unfold z2_wrap_lat_in z2_wrap_lat_out
    split_ifs
    · exact z2_wrap_geographic_there phi _ e0 e1
    · rfl
  obtain ⟨lam, hl⟩ := z2_wrap_prepare f _ _ hr ten lat
  rw [same] at hl
  obtain ⟨-, ⟨k, hk, k0⟩, r, -⟩ := z2_wrap_enter f _ _ lam phi hr hl
  have e : lam = l + 2 * π * ((j + k : ℤ) : ℝ) := by rw [hk]; push_cast; ring
  refine ⟨j + k, by rw [hj, hl, e], fun ho => by rw [j1 ho, k0 ho]; rfl, fun ho => by rw [← e]; exact r ho⟩

/-- The longitude `x` is in the turn that a step writes: around `+lon_wrap`; without a wrap, around `s`, or anywhere with `+over`. -/
def Z2WrapOutTurn (f : Frame ℝ) (s x : ℝ) : Prop :=
  (∀ w, f.lon_wrap = some w → |x - w| < π - 1.0e-12) ∧ (f.lon_wrap = none → f.over = true ∨ |x - s| < π - 1.0e-12)

/-- What is written for a longitude that went out of the frame and in again. -/
theorem z2_wrap_write (f : Frame ℝ) (s l : ℝ) (k : ℤ) (k0 : f.over = true → k = 0) (k1 : f.over = false → |l + 2 * π * k| < π + 1.0e-12) :
    ∃ n : ℤ, wrap_longitude f.lon_wrap (s + (l + 2 * π * k)) = s + l + 2 * π * n ∧ (Z2WrapOutTurn f s (s + l) → n = 0) ∧
      (∀ w, f.lon_wrap = some w → |s + l + 2 * π * n - w| < π + 1.0e-12) := by
  cases hw : f.lon_wrap with
  | none =>
    refine ⟨k, by simp only [wrap_longitude, id_run, id_pure]; ring, fun h => ?_, by simp⟩
    rcases h.2 hw with h | h
    · exact k0 h
    · cases ho : f.over
      · exact z2_wrap_zero_turns 0 l k (by simpa using h) (by simpa using k1 ho)
      · exact k0 ho
  | some w =>
    obtain ⟨⟨m, hm⟩, r⟩ := wrap_longitude_spec w (s + (l + 2 * π * k))
    have e : wrap_longitude (some w) (s + (l + 2 * π * k)) = s + l + 2 * π * ((k - m : ℤ) : ℝ) := by rw [hm]; push_cast; ring
    rw [e] at r
    refine ⟨k - m, e, fun h => z2_wrap_zero_turns w (s + l) _ (h.1 w hw) r, fun w' hw' => ?_⟩
    cases hw'
    exact r

/-- `r` is what the forward gives for the inverse of `q`: `q` itself, its longitude moved by whole turns to the turn that the step writes,
and not moved when it was there. -/
structure Z2WrapForth (f : Frame ℝ) (s : ℝ) (q r : Coord ℝ) : Prop where
  turns : ∃ k : ℤ, r = { q with x := q.x + 2 * π * k }
  turn : ∀ w, f.lon_wrap = some w → |r.x - w| < π + 1.0e-12
  exact : Z2WrapOutTurn f s q.x → r = q

private theorem forth_mk (f : Frame ℝ) (s : ℝ) (q : Coord ℝ) (n : ℤ) (h1 : Z2WrapOutTurn f s q.x → n = 0)
    (h2 : ∀ w, f.lon_wrap = some w → |q.x + 2 * π * n - w| < π + 1.0e-12) : Z2WrapForth f s q { q with x := q.x + 2 * π * n } :=
  ⟨⟨n, rfl⟩, h2, fun h => by simp [h1 h]⟩

/-- `longlat`: both ways answer, and the point comes back. -/
theorem z2_wrap_longlat_forth (self : LongLat ℝ) (q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vfr_meter * self.frame.vto_meter = 1) (e0 : 0 < self.frame.factor_one_es) (e1 : self.frame.factor_one_es ≤ 1)
    (hy : |q.y| ≤ π / 2) (hx : self.frame.over = true → |q.x + self.frame.from_greenwich + self.frame.lam0| ≤ 10) :
    ∃ c r, self.inverse q = .ok c ∧ self.forward c = .ok r ∧ Z2WrapForth self.frame 0 q r := by
  obtain ⟨k, hk, k0, k1⟩ := z2_wrap_frame_forth self.frame q.x q.y hr e0 e1 hy hx
  obtain ⟨n, hn, n0, n1⟩ := z2_wrap_write self.frame 0 q.x k k0 k1
  simp only [zero_add] at hn n0 n1
  refine ⟨_, _, z2_wrap_longlat_inverse self q, ?_, forth_mk self.frame 0 q n n0 n1⟩
  unfold LongLat.forward
  simp only [hk, hn, num_mul, num_add, num_sub, sub_add_cancel, ← mul_assoc, hv, one_mul, bind, Except.bind, pure, Except.pure]

/-- `geogoffset`: the same, when the latitude less `+dlat` stays between the poles. -/
theorem z2_wrap_geogoffset_forth (a : Gen.projections.affine.Affine ℝ) (ha : a.angular = true) (hfw : a.forward = .identity)
    (hrv : a.reverse = some .identity) (ht : a.off.t = 0) (q : Coord ℝ) (hr : a.frame.prepare = .Run)
    (hv : a.frame.vfr_meter * a.frame.vto_meter = 1) (e0 : 0 < a.frame.factor_one_es) (e1 : a.frame.factor_one_es ≤ 1)
    (hy : |q.y - a.off.y| ≤ π / 2) (hx : a.frame.over = true → |q.x - a.off.x + a.frame.from_greenwich + a.frame.lam0| ≤ 10) :
    ∃ c r, a.inverse q = .ok c ∧ a.forward' c = .ok r ∧ Z2WrapForth a.frame a.off.x q r := by
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  obtain ⟨k, hk, k0, k1⟩ := z2_wrap_frame_forth a.frame (q.x - a.off.x) (q.y - a.off.y) hr e0 e1 hy hx
  obtain ⟨n, hn, n0, n1⟩ := z2_wrap_write a.frame a.off.x (q.x - a.off.x) k k0 k1
  simp only [add_sub_cancel] at hn n0 n1
  have fin : ∀ l p, Gen.projections.affine.finish_angular a.frame l p = finish_angular a.frame l p := fun _ _ => rfl
  refine ⟨⟨(finish_angular a.frame (q.x - a.off.x) (q.y - a.off.y)).1, (finish_angular a.frame (q.x - a.off.x) (q.y - a.off.y)).2,
    a.frame.vto_meter * q.z - a.frame.z0 - a.off.z, q.t⟩, _, ?_, ?_, forth_mk a.frame a.off.x q n n0 n1⟩
  · unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw
    simp only [ha, if_true, hrv, Gen.projections.affine.apply_reverse, Gen.projections.affine.Coeffs.identity, num_add, num_sub, num_mul,
      zl, ol, ht, zero_mul, add_zero, zero_add, one_mul, sub_zero, bind, Except.bind, pure, Except.pure, fin]
  · unfold Gen.projections.affine.Affine.forward' Gen.projections.affine.Affine.forward_angular Gen.projections.affine.Affine.forward_raw
    simp only [ha, if_true, hk, hfw, Gen.projections.affine.apply_forward, Gen.projections.affine.Coeffs.identity, num_add, num_sub,
      num_mul, zl, ol, ht, zero_mul, add_zero, zero_add, one_mul, bind, Except.bind, pure, Except.pure, hn, add_sub_cancel,
      sub_add_cancel, ← mul_assoc, hv]

/-- `geoc`: the same, the geocentric latitude within `1e-9 * ((1 + 1e-9) / (1 - e²) - 1)` rad of itself, and exactly off the last
`1e-9` rad before the poles. -/
theorem z2_wrap_geoc_forth (self : Gen.projections.spheroid.Geoc ℝ) (q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vfr_meter * self.frame.vto_meter = 1) (e0 : 0 < self.frame.factor_one_es) (e1 : self.frame.factor_one_es ≤ 1)
    (o0 : 0 < self.frame.earth.one_es) (o1 : self.frame.earth.one_es ≤ 1)
    (hy : |q.y| ≤ π / 2) (hx : self.frame.over = true → |q.x + self.frame.from_greenwich + self.frame.lam0| ≤ 10) :
    ∃ c r, self.inverse q = .ok c ∧ self.forward c = .ok r ∧ Z2WrapForth self.frame 0 q { r with y := q.y } ∧
      |r.y - q.y| ≤ 1e-9 * ((1 + 1e-9) / self.frame.earth.one_es - 1) ∧
      (π / 2 - 1.0e-9 < |q.y| ∨ |arctan (tan q.y / self.frame.earth.one_es)| ≤ π / 2 - 1.0e-9 → r.y = q.y) := by
  have hy' : |geocentric_to_geographic q.y self.frame.earth.one_es| ≤ π / 2 := by
    unfold geocentric_to_geographic
    simp only []
    split_ifs
    · exact hy
    · exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
  obtain ⟨k, hk, k0, k1⟩ := z2_wrap_frame_forth self.frame q.x (geocentric_to_geographic q.y self.frame.earth.one_es) hr e0 e1 hy' hx
  obtain ⟨n, hn, n0, n1⟩ := z2_wrap_write self.frame 0 q.x k k0 k1
  simp only [zero_add] at hn n0 n1
  obtain ⟨b1, b2⟩ := z2_wrap_geocentric_there q.y self.frame.earth.one_es o0 o1
  refine ⟨⟨(finish_angular self.frame q.x (geocentric_to_geographic q.y self.frame.earth.one_es)).1,
    (finish_angular self.frame q.x (geocentric_to_geographic q.y self.frame.earth.one_es)).2, self.frame.vto_meter * q.z - self.frame.z0, q.t⟩,
    ⟨q.x + 2 * π * n, geographic_to_geocentric (geocentric_to_geographic q.y self.frame.earth.one_es) self.frame.earth.one_es, q.z, q.t⟩,
    ?_, ?_, forth_mk self.frame 0 q n n0 n1, b1, b2⟩
  · unfold Gen.projections.spheroid.Geoc.inverse finish_angular
    simp only [num_isNan, Bool.false_eq_true, or_self, if_false]
    by_cases h1 : self.frame.over = true <;> by_cases h2 : self.frame.geoc = true <;>
      simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> rfl
  · unfold Gen.projections.spheroid.Geoc.forward
    simp only [num_isNan, Bool.false_eq_true, or_self, if_false, hk, hn, num_mul, num_add, num_sub, sub_add_cancel, ← mul_assoc, hv, one_mul,
      bind, Except.bind, pure, Except.pure]

/-- `vertoffset`: the same; the height too, but for the slope in longitude over `k` turns. `k` is -1, 0 or 1, and not 0 only without `+over`
and within `1e-12` rad of the meridian opposite to `+lon_0`. -/
theorem z2_wrap_vertoffset_forth (self : Gen.projections.affine.VertOffset ℝ) (q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vfr_meter * self.frame.vto_meter = 1) (e0 : 0 < self.frame.factor_one_es) (e1 : self.frame.factor_one_es ≤ 1)
    (hy : |q.y| ≤ π / 2) (hx : self.frame.over = true → |q.x + self.frame.from_greenwich| ≤ 10) :
    ∃ c r, self.inverse q = .ok c ∧ self.forward c = .ok r ∧ Z2WrapForth self.frame self.frame.lam0 q { r with z := q.z } ∧
      ∃ k : ℤ, r.z = q.z + self.frame.vfr_meter * (self.slope_lon * self.nu0 * (2 * π * k) * cos q.y) ∧ |k| ≤ 1 ∧
        (self.frame.over = true ∨ |angle.adjlon (q.x - self.frame.lam0)| < π - 1.0e-12 → k = 0) := by
  obtain ⟨l, hl⟩ : ∃ l, l = (if ¬ self.frame.over = true then angle.adjlon (q.x - self.frame.lam0) else q.x - self.frame.lam0) := ⟨_, rfl⟩
  obtain ⟨i, hi, i0⟩ : ∃ i : ℤ, l = q.x - self.frame.lam0 + 2 * π * i ∧ (self.frame.over = true → i = 0) := by
    by_cases ho : self.frame.over = true
    · exact ⟨0, by rw [hl]; simp [ho], fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := angle.adjlon_congr (q.x - self.frame.lam0)
      exact ⟨-i, by rw [hl, if_pos ho, hi]; push_cast; ring, fun h => absurd h ho⟩
  obtain ⟨k, hk, k0, k1⟩ := z2_wrap_frame_forth self.frame l q.y hr e0 e1 hy (fun ho => by
    rw [hi, i0 ho]; convert hx ho using 2; push_cast; ring)
  have e : l + 2 * π * k = q.x - self.frame.lam0 + 2 * π * ((i + k : ℤ) : ℝ) := by rw [hi]; push_cast; ring
  obtain ⟨n, hn, n0, n1⟩ := z2_wrap_write self.frame self.frame.lam0 (q.x - self.frame.lam0) (i + k)
    (fun ho => by rw [i0 ho, k0 ho]; rfl) (fun ho => by rw [← e]; exact k1 ho)
  rw [← e] at hn
  simp only [add_sub_cancel] at hn n0 n1
  have fin : ∀ l p, Gen.projections.affine.finish_angular self.frame l p = finish_angular self.frame l p := fun _ _ => rfl
  refine ⟨⟨(finish_angular self.frame l q.y).1, (finish_angular self.frame l q.y).2,
      self.frame.vto_meter * q.z - self.frame.z0 - self.offset q.y l, q.t⟩,
    ⟨q.x + 2 * π * n, q.y, self.frame.vfr_meter * (self.frame.vto_meter * q.z - self.frame.z0 - self.offset q.y l +
      self.offset q.y (l + 2 * π * k) + self.frame.z0), q.t⟩, ?_, ?_, forth_mk self.frame self.frame.lam0 q n n0 n1, ?_⟩
  · unfold Gen.projections.affine.VertOffset.inverse
    simp only [num_mul, num_add, num_sub, fin]
    by_cases ho : self.frame.over = true
    · simp only [ho, not_true_eq_false, if_false] at hl ⊢
      simp only [← hl]; rfl
    · have ho' : self.frame.over = false := by simpa using ho
      simp only [ho', Bool.false_eq_true, not_false_eq_true, if_true] at hl ⊢
      simp only [← hl]; rfl
  · unfold Gen.projections.affine.VertOffset.forward
    simp only [hk, num_mul, num_add, num_sub, bind, Except.bind, pure, Except.pure]
    rw [show l + 2 * π * k + self.frame.lam0 = self.frame.lam0 + (l + 2 * π * k) by ring, hn]
  · by_cases ho : self.frame.over = true
    · refine ⟨0, ?_, by simp, fun _ => rfl⟩
      simp only [k0 ho, Int.cast_zero, mul_zero, add_zero, zero_mul, sub_add_cancel, ← mul_assoc, hv, one_mul]
    · have ho' : self.frame.over = false := by simpa using ho
      have la : l = angle.adjlon (q.x - self.frame.lam0) := by rw [hl, if_pos ho]
      have ll : angle.adjlon l = l := by rw [la, angle.adjlon_idem]
      have lk : angle.adjlon (l + 2 * π * k) = l + 2 * π * k := by rw [angle.adjlon_eq, if_pos (k1 ho')]
      have diff : self.offset q.y (l + 2 * π * k) = self.offset q.y l + self.slope_lon * self.nu0 * (2 * π * k) * cos q.y := by
        unfold Gen.projections.affine.VertOffset.offset
        simp only [ll, lk, ite_self, num_mul, num_add, num_sub, num_cos]
        ring
      obtain ⟨k', hk', b1, b2, -⟩ := z2_wrap_adjlon_names l k
      have same : k' = k := by
        rw [lk, ll] at hk'
        have hp := pi_pos
        have : (k' : ℝ) = k := by
          have : 2 * π * (k : ℝ) = 2 * π * k' := by linarith
          exact (mul_left_cancel₀ (by positivity) this).symm
        exact_mod_cast this
      subst same
      refine ⟨k', ?_, b1, ?_⟩
      · simp only [diff]
        rw [show self.frame.vto_meter * q.z - self.frame.z0 - self.offset q.y l + (self.offset q.y l +
          self.slope_lon * self.nu0 * (2 * π * k') * cos q.y) + self.frame.z0 =
          self.frame.vto_meter * q.z + self.slope_lon * self.nu0 * (2 * π * k') * cos q.y by ring, mul_add, ← mul_assoc, hv, one_mul]
      · rintro (h | h)
        · exact absurd h ho
        · rw [← la] at h
          exact b2 (by rw [ll]; exact h)

end ProjModel
