import ProjProofs.Core.Infinite
import ProjProofs.Core.Z3Frame
import ProjProofs.Projections.Z2WrapSteps
import ProjProofs.Projections.Z2WrapFinal

/-! # Every step that reads a longitude, there and back, at the edge of a turn too

`longlat`, `geogoffset`, `geoc`, `vertoffset`, `unitconvert`, `cart` and any projection, for every longitude they accept. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

private theorem entered3 {f : Frame ℝ} {c q : Coord ℝ} {k : ℝ × ℝ → Except TransformError (Coord ℝ)}
    (ok : (prepare_forward f c.x c.y >>= k) = .ok q) : ∃ lam phi, prepare_forward f c.x c.y = .ok (lam, phi) ∧ k (lam, phi) = .ok q := by
  cases hp : prepare_forward f c.x c.y with
  | error e => rw [hp] at ok; cases ok
  | ok p => rw [hp] at ok; exact ⟨p.1, p.2, rfl, ok⟩

/-- Without `+over`, a name in the turn around 0 of a longitude up to 10 rad is all that `Z3Name` says. -/
theorem z3_name_of_turn (f : Frame ℝ) (s x x' : ℝ) (k : ℤ) (ho : f.over = false) (ten : |x| ≤ 10) (hk : x' = x + 2 * π * k)
    (r : |x'| < π + 1.0e-12) : Z3Name f s x x' := by
  have r0 : |x + 2 * π * k - 0| < π + 1.0e-12 := by rw [sub_zero, ← hk]; exact r
  refine ⟨k, hk, fun _ => ⟨r, ?_, fun h => by simpa using z3_turned 0 x k r0 h⟩, fun h => by rw [ho] at h; cases h⟩
  have b := z3_turns_bound 0 x k r0
  rw [sub_zero] at b
  have hp := pi_gt_d4
  have : |(k : ℝ)| < 3 := by norm_num at b hp ⊢; nlinarith [abs_nonneg (k : ℝ), pi_lt_d4]
  have : |k| < 3 := by exact_mod_cast this
  omega

/-- `longlat`. -/
theorem z3_longlat (self : LongLat ℝ) (c q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1) (ok : self.forward c = .ok q) :
    ∃ d, self.inverse q = .ok d ∧ Z3Back self.frame (0 - self.frame.from_greenwich - self.frame.lam0) c d := by
  unfold LongLat.forward at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered3 ok
  cases ok
  obtain ⟨m, hm, m0, mw⟩ := z3_wrap_moves self.frame.lon_wrap lam
  have b := z3_frame_back self.frame c 0 lam phi m hr hp m0 (by simpa only [zero_add] using mw)
  refine ⟨_, z2_wrap_longlat_inverse self _, ?_⟩
  simp only [hm, num_mul, num_add, num_sub, ← mul_assoc, hv, one_mul, add_sub_cancel_right]
  exact b

/-- `geogoffset`, whatever the offsets. -/
theorem z3_geogoffset (a : Gen.projections.affine.Affine ℝ) (ha : a.angular = true) (hfw : a.forward = .identity)
    (hrv : a.reverse = some .identity) (ht : a.off.t = 0) (c q : Coord ℝ) (hr : a.frame.prepare = .Run)
    (hv : a.frame.vto_meter * a.frame.vfr_meter = 1) (ok : a.forward' c = .ok q) :
    ∃ d, a.inverse q = .ok d ∧ Z3Back a.frame (a.off.x - a.frame.from_greenwich - a.frame.lam0) c d := by
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  unfold Gen.projections.affine.Affine.forward' Gen.projections.affine.Affine.forward_angular Gen.projections.affine.Affine.forward_raw at ok
  simp only [ha, if_true] at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered3 ok
  cases ok
  obtain ⟨m, hm, m0, mw⟩ := z3_wrap_moves a.frame.lon_wrap (a.off.x + lam)
  have b := z3_frame_back a.frame c a.off.x lam phi m hr hp m0 mw
  refine ⟨_, ?_, b⟩
  unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw
  simp only [ha, if_true, hrv, hfw, Gen.projections.affine.apply_reverse, Gen.projections.affine.apply_forward,
    Gen.projections.affine.Coeffs.identity, num_add, num_sub, num_mul, zl, ol, ht, zero_mul, add_zero, zero_add, one_mul, sub_zero, hm,
    add_sub_cancel_left, add_sub_cancel_right, ← mul_assoc, hv, bind, Except.bind, pure, Except.pure]
  rw [show a.off.x + lam + 2 * π * m - a.off.x = lam + 2 * π * m by ring]
  rfl

/-- `geoc`, every latitude from pole to pole. -/
theorem z3_geoc (self : Gen.projections.spheroid.Geoc ℝ) (c q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1) (e0 : 0 < self.frame.earth.one_es) (e1 : self.frame.earth.one_es ≤ 1)
    (ok : self.forward c = .ok q) :
    ∃ d, self.inverse q = .ok d ∧ Z3Back self.frame (0 - self.frame.from_greenwich - self.frame.lam0) c d := by
  unfold Gen.projections.spheroid.Geoc.forward at ok
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false] at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered3 ok
  cases ok
  obtain ⟨m, hm, m0, mw⟩ := z3_wrap_moves self.frame.lon_wrap lam
  have b := z3_frame_back self.frame c 0 lam phi m hr hp m0 (by simpa only [zero_add] using mw)
  refine ⟨_, ?_, b⟩
  unfold Gen.projections.spheroid.Geoc.inverse finish_angular
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, z2_wrap_geographic_there phi _ e0 e1, hm, num_mul, num_add, num_sub,
    ← mul_assoc, hv, one_mul, add_sub_cancel_right]
  by_cases h1 : self.frame.over = true <;> by_cases h2 : self.frame.geoc = true <;>
    simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> rfl

/-! ## `unitconvert` -/

/-- `unitconvert` to radians from another unit: its inverse reduces nothing, so the longitude comes back in the turn of `+lon_wrap`, itself
exactly when it was there, and the rest of the point comes back as it was. -/
theorem z3_unitconvert_to_radians (u : Gen.projections.conversions.UnitConvert ℝ) (c q : Coord ℝ) (hxy : u.xy_factor ≠ 0) (hz : u.z_factor ≠ 0)
    (ti : u.t_in = none) (tu : u.t_out = none) (hr : u.right = .Radians) (v : u.vfr_meter = 1) (z0 : u.z0 = 0) (hl : u.left ≠ .Radians)
    (ok : u.forward c = .ok q) :
    ∃ k : ℤ, u.inverse q = .ok { c with x := c.x + 2 * π / u.xy_factor * k } ∧ (u.lon_wrap = none → k = 0) ∧
      ∀ w, u.lon_wrap = some w → |(c.x + 2 * π / u.xy_factor * k) * u.xy_factor - w| < π + 1.0e-12 ∧
        2 * π * |(k : ℝ)| < |c.x * u.xy_factor - w| + π + 1.0e-12 ∧ (k = 0 ↔ |c.x * u.xy_factor - w| < π + 1.0e-12) := by
  obtain ⟨m, hm, m0, mw⟩ := z3_wrap_moves u.lon_wrap (c.x * u.xy_factor)
  have hf : u.forward c = .ok ⟨c.x * u.xy_factor + 2 * π * m, c.y * u.xy_factor, c.z * u.z_factor, c.t⟩ := by
    unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
      Gen.projections.conversions.convert_time
    simp only [num_isFinite, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure, hr, if_true, v, z0,
      add_zero, one_mul, hm]
  rw [hf] at ok
  cases ok
  refine ⟨m, ?_, m0, fun w hw => ?_⟩
  · unfold Gen.projections.conversions.UnitConvert.inverse Gen.projections.conversions.UnitConvert.convert
      Gen.projections.conversions.convert_time_inverse
    simp only [num_isFinite, not_true_eq_false, if_false, ti, tu, num_mul, num_add, num_div, id_run, id_pure, num_ofScientific, one_lit, hl, pure,
      Except.pure, if_false, Except.ok.injEq]
    obtain ⟨x, y, z, t⟩ := c
    simp only [Coord.mk.injEq, and_true]
    exact ⟨by field_simp, by field_simp, by field_simp⟩
  · obtain ⟨a, b⟩ := mw w hw
    refine ⟨?_, z3_turns_bound w _ m a, b⟩
    rwa [show (c.x + 2 * π / u.xy_factor * m) * u.xy_factor = c.x * u.xy_factor + 2 * π * m by field_simp]

/-- `unitconvert` from radians to another unit: no `+lon_wrap` is applied there, and the inverse reduces to the turn around 0 without `+over`.
It adds `+pm` and `+lon_0`, which the forward does not take away, so their sum must be zero. -/
theorem z3_unitconvert_from_radians (u : Gen.projections.conversions.UnitConvert ℝ) (c q : Coord ℝ) (hxy : u.xy_factor ≠ 0)
    (hz : u.z_factor ≠ 0) (ti : u.t_in = none) (tu : u.t_out = none) (hr : u.right ≠ .Radians) (hl : u.left = .Radians)
    (g0 : u.from_greenwich + u.lam0 = 0) (hg : u.geoc = false) (ok : u.forward c = .ok q) :
    ∃ k : ℤ, u.inverse q = .ok { c with x := c.x + 2 * π * k } ∧ (u.over = true → k = 0) ∧
      (u.over = false → |c.x + 2 * π * k| < π + 1.0e-12 ∧ 2 * π * |(k : ℝ)| < |c.x| + π + 1.0e-12 ∧ (k = 0 ↔ |c.x| < π + 1.0e-12)) := by
  have hf : u.forward c = .ok ⟨c.x * u.xy_factor, c.y * u.xy_factor, c.z * u.z_factor, c.t⟩ := by
    unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
      Gen.projections.conversions.convert_time
    simp only [num_isFinite, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure, hr, if_false]
  rw [hf] at ok
  cases ok
  have inv : u.inverse ⟨c.x * u.xy_factor, c.y * u.xy_factor, c.z * u.z_factor, c.t⟩ =
      .ok { c with x := if u.over = true then c.x else angle.adjlon c.x } := by
    unfold Gen.projections.conversions.UnitConvert.inverse Gen.projections.conversions.UnitConvert.convert
      Gen.projections.conversions.convert_time_inverse
    simp only [num_isFinite, not_true_eq_false, if_false, ti, tu, num_mul, num_add, num_div, id_run, id_pure, num_ofScientific, one_lit, hl,
      if_true, g0, add_zero, hg, Bool.false_eq_true, pure, Except.pure]
    rw [show c.x * u.xy_factor * (1 / u.xy_factor) = c.x by field_simp,
      show c.y * u.xy_factor * (1 / u.xy_factor) = c.y by field_simp, show c.z * u.z_factor * (1 / u.z_factor) = c.z by field_simp]
    by_cases ho : u.over = true <;> simp [ho]
  by_cases ho : u.over = true
  · exact ⟨0, by rw [inv]; simp [ho], fun _ => rfl, by simp [ho]⟩
  · obtain ⟨m, hm, -, mw⟩ := z3_wrap_moves (some 0) c.x
    obtain ⟨a, b⟩ := mw 0 rfl
    simp only [sub_zero] at a b
    have e : angle.adjlon c.x = c.x + 2 * π * m := by rw [← hm]; simp [wrap_longitude]
    exact ⟨m, by rw [inv, if_neg ho, e], fun h => absurd h ho, fun _ => ⟨a, by simpa using z3_turns_bound 0 c.x m (by simpa using a), b⟩⟩

/-! ## Projections and `cart`: the longitude only goes out by the frame -/

/-- The name of a longitude that no `+lon_wrap` touches: the one with `+over`, and the one of `Z3Name` without. -/
abbrev Z3Own (f : Frame ℝ) (x x' : ℝ) : Prop := Z3Name { f with lon_wrap := none } 0 x x'

/-- Out of the frame from any name `lam + 2πi` of the longitude that went in. With `+over`, `i` must be 0 for the longitude itself. -/
theorem z3_own (f : Frame ℝ) (x y lam phi phi' : ℝ) (i : ℤ) (hr : f.prepare = .Run) (ok : prepare_forward f x y = .ok (lam, phi))
    (hi : f.over = true → i = 0) :
    ∃ x', finish_angular f (lam + 2 * π * i) phi' = (x', z2_wrap_lat_out f phi') ∧ Z3Own f x x' := by
  obtain ⟨-, ⟨k, hk, k0⟩, -, -⟩ := z2_wrap_enter f x y lam phi hr ok
  obtain ⟨j, hj, j1, j2⟩ := z2_wrap_leave f x phi' (k + i)
  rw [show x - f.from_greenwich - f.lam0 + 2 * π * ((k + i : ℤ) : ℝ) = lam + 2 * π * i by rw [hk]; push_cast; ring] at hj
  refine ⟨_, hj, ?_⟩
  cases ho : f.over
  · exact z3_name_of_turn { f with lon_wrap := none } 0 x _ j ho (z2_wrap_enter f x y lam phi hr ok).1 rfl (j2 ho)
  · exact ⟨j, rfl, fun h => absurd (ho.symm.trans h) (by simp), fun _ => ⟨fun _ => by rw [j1 ho, k0 ho, hi ho]; rfl, by simp⟩⟩

/-- Any projection, wherever its kernel gives its point back (with the latitude `phi'`, and the longitude up to `i` turns, none with `+over`):
the step gives the point back with a name of its longitude, for every longitude accepted. The kernel is asked only at the plane point that the
step gave. -/
theorem z3_projection (f : Frame ℝ) (K : Kernel ℝ) (ha : f.earth.a' * f.earth.ra' = 1) (hu : f.fr_meter * f.to_meter = 1)
    (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (c d : Coord ℝ) (phi' : ℝ) (hy : |c.y| ≤ π / 2)
    (ok : (Classic.new f K).forward c = .ok d)
    (hk : ∀ lam X Y, prepare_forward f c.x c.y = .ok (lam, c.y) → K.forward lam c.y = .ok (X, Y) → X = (f.to_meter * d.x - f.x0) * f.earth.ra' →
      Y = (f.to_meter * d.y - f.y0) * f.earth.ra' → ∃ i : ℤ, K.inverse X Y = .ok (lam + 2 * π * i, phi') ∧ (f.over = true → i = 0)) :
    ∃ x', (Classic.new f K).inverse d = .ok { c with x := x', y := phi' } ∧ Z3Own f c.x x' := by
  unfold Classic.forward Classic.new at ok
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false] at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered3 ok
  obtain ⟨-, -, -, t, ht, hphi⟩ := z2_wrap_enter f c.x c.y lam phi hr hp
  rw [latitude_gate_ok c.y hy] at ht
  cases ht
  have e : phi = c.y := by rw [hphi]; simp [z2_wrap_lat_in, hg]
  subst e
  cases hf : K.forward lam c.y with
  | error e => simp only [hf, bind, Except.bind] at ok; cases ok
  | ok P =>
    obtain ⟨X, Y⟩ := P
    simp only [hf, bind, Except.bind, pure, Except.pure, num_mul, num_add] at ok
    cases ok
    have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
    have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
    have cancel : ∀ v off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a' * v + off)) - off) * f.earth.ra' = v := by
      intro v off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_comm, ← mul_assoc, mul_comm f.earth.ra', ha, one_mul]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    obtain ⟨i, ki, hi⟩ := hk lam X Y hp hf (cancel X f.x0).symm (cancel Y f.y0).symm
    obtain ⟨x', hx, n⟩ := z3_own f c.x c.y lam c.y phi' i hr hp hi
    refine ⟨x', ?_, n⟩
    unfold finish_angular z2_wrap_lat_out at hx
    unfold Classic.inverse Classic.new
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, if_false, num_mul, num_sub, num_add, cancel, ki, hz, hg, bind, Except.bind, pure,
      Except.pure, id_run, id_pure, Prod.mk.injEq] at hx ⊢
    by_cases ho : f.over = true
    · simp only [ho, not_true_eq_false, if_false] at hx ⊢
      injection hx with h1 _
      rw [h1]
    · have ho' : f.over = false := by simpa using ho
      simp only [ho', Bool.false_eq_true, not_false_eq_true, if_true] at hx ⊢
      injection hx with h1 _
      rw [h1]

/-- `cart`, every longitude up to 10 rad, with or without `+over`, no `+geoc`, on an ellipsoid like the Earth, off the poles and above
`-a/100`: with `+over` the longitude comes back as the name whose distance to the central meridian is in `(-π, π]`. -/
theorem z3_cart (s : CartStep ℝ) (hE : X3Bowring.Earthlike s.frame.earth) (hr : s.frame.prepare = .Run)
    (hu : s.frame.fr_meter * s.frame.to_meter = 1) (hg : s.frame.geoc = false) (c q : Coord ℝ) (hy : |c.y| < π / 2)
    (hh : -(s.frame.earth.a / 100) ≤ c.z) (ok : s.forward c = .ok q) :
    ∃ d, ∃ k : ℤ, s.inverse q = .ok d ∧ d.x = c.x + 2 * π * k ∧
      (s.frame.over = false → |d.x| < π + 1.0e-12 ∧ |k| ≤ 2 ∧ (k ≠ 0 → π - 1.0e-12 < |c.x|)) ∧
      (-π < c.x - s.frame.from_greenwich - s.frame.lam0 → c.x - s.frame.from_greenwich - s.frame.lam0 ≤ π → s.frame.over = true → k = 0) ∧
      |d.y - c.y| ≤ s.frame.earth.es ^ 3 * c.z ^ 2 * s.frame.earth.a / (s.frame.earth.a + c.z) ^ 3 ∧ d.t = c.t := by
  obtain ⟨d, k, e1, e2, r, ex, e3, -, e5⟩ := z2_wrap_cart s hE hr hu hg c q hy hh ok
  refine ⟨d, k, e1, e2, fun ho => ⟨r ho, ?_, fun h => ?_⟩, fun a b ho => ?_, e3, e5⟩
  · unfold CartStep.forward at ok
    obtain ⟨lam, phi, hp, -⟩ := entered3 ok
    have ten := (z2_wrap_enter s.frame c.x c.y lam phi hr hp).1
    have b := z3_turns_bound 0 c.x k (by simpa [e2] using r ho)
    rw [sub_zero] at b
    have hp := pi_gt_d4
    have : |(k : ℝ)| < 3 := by norm_num at b hp ⊢; nlinarith [abs_nonneg (k : ℝ), pi_lt_d4]
    have : |k| < 3 := by exact_mod_cast this
    omega
  · simpa using z3_turned 0 c.x k (by simpa [e2] using r ho) h
  · have same := ex (Or.inr ⟨ho, a, b⟩)
    rw [e2] at same
    have hp := pi_pos
    have : (k : ℝ) = 0 := by
      rcases mul_eq_zero.mp (show 2 * π * (k : ℝ) = 0 by linarith) with h | h
      · linarith
      · exact h
    exact_mod_cast this

/-! ## `vertoffset` -/

/-- `vertoffset` with no condition: the longitude as `Z3Name` says, and the height itself, or, only within `1e-12` rad of the meridian opposite
to `+lon_0` and with a wrap, off by exactly one turn of the slope in longitude, up or down. -/
theorem z3_vertoffset (self : Gen.projections.affine.VertOffset ℝ) (c q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1) (ok : self.forward c = .ok q) :
    ∃ lam phi d, prepare_forward self.frame c.x c.y = .ok (lam, phi) ∧ self.inverse q = .ok d ∧
      Z3Back self.frame (self.frame.lam0 - self.frame.from_greenwich - self.frame.lam0) c { d with z := c.z } ∧
      (d.z = c.z ∨
        (|d.z - c.z| = 2 * π * |self.slope_lon * self.nu0 * cos phi| ∧ self.frame.lon_wrap ≠ none ∧
          π - 1.0e-12 ≤ |angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0)| ∧
          |angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0)| < π + 1.0e-12)) := by
  obtain ⟨lam, phi, d, k, hp, hi, b, hz, k1, k2, -, k4⟩ := z2_wrap_vertoffset self c q hr hv ok
  refine ⟨lam, phi, d, hp, hi, ⟨?_, b.lat, rfl, b.time⟩, ?_⟩
  · obtain ⟨m, hm, m0, mw⟩ := z3_wrap_moves self.frame.lon_wrap (self.frame.lam0 + lam)
    have b' := z3_frame_back self.frame c self.frame.lam0 lam phi m hr hp m0 mw
    show Z3Name _ _ _ d.x
    by_cases ho : self.frame.over = true
    · have e : d.x = (finish_angular self.frame (lam + 2 * π * m) phi).1 := by
        unfold Gen.projections.affine.VertOffset.forward at ok
        simp only [hp, bind, Except.bind, pure, Except.pure, num_mul, num_add] at ok
        cases ok
        unfold Gen.projections.affine.VertOffset.inverse at hi
        have fin : ∀ l p, Gen.projections.affine.finish_angular self.frame l p = finish_angular self.frame l p := fun _ _ => rfl
        have l0 : self.frame.lam0 + lam + 2 * π * m - self.frame.lam0 = lam + 2 * π * m := by ring
        simp only [num_mul, num_add, num_sub, add_comm lam self.frame.lam0, hm, l0, fin, ho, not_true_eq_false, if_false] at hi
        cases hi; rfl
      rw [e]; exact b'.name
    · have ho' : self.frame.over = false := by simpa using ho
      obtain ⟨n, hn⟩ := b.turns
      exact z3_name_of_turn self.frame _ c.x d.x n ho' (z2_wrap_enter self.frame c.x c.y lam phi hr hp).1 hn (b.range ho')
  · by_cases k0 : k = 0
    · left; rw [hz, k0]; simp
    · right
      have ka : |k| = 1 := le_antisymm k1 (Int.one_le_abs k0)
      have kr : |(k : ℝ)| = 1 := by exact_mod_cast ka
      refine ⟨?_, fun h => k0 (k4 h), ?_, angle.adjlon_range _⟩
      · rw [hz, sub_sub_cancel_left, abs_neg, show self.slope_lon * self.nu0 * (2 * π * k) * cos phi =
          2 * π * (self.slope_lon * self.nu0 * cos phi) * k by ring, abs_mul, kr, mul_one, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      · by_contra h
        exact k0 (k2 (not_le.mp h))

end ProjModel
