import ProjProofs.Core.Z2WrapFrame
import ProjProofs.Projections.FinalAMolo
import ProjModel.Gen.engine.framed.s02

/-! # Every step that writes a longitude, there and back: any `+lon_wrap`, with or without `+over`, `+geoc` or not

Wherever the forward answers, for a longitude up to 10 rad and a latitude up to the poles, the inverse answers and gives the point back,
its longitude a whole number of turns away. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- With `+over`, a longitude in its turn is not moved by the wrap. -/
theorem z2_wrap_still (f : Frame ℝ) (c : Coord ℝ) (off lam phi : ℝ) (m : ℤ) (hr : f.prepare = .Run)
    (ok : prepare_forward f c.x c.y = .ok (lam, phi)) (hm : (∀ w, f.lon_wrap = some w → |off + lam - w| < π) → m = 0) :
    f.over = true → Z2WrapInTurn f (off - f.from_greenwich - f.lam0) c.x → m = 0 := by
  intro ho h
  obtain ⟨-, ⟨k, hk, k0⟩, -⟩ := z2_wrap_enter f c.x c.y lam phi hr ok
  apply hm
  intro w hw
  unfold Z2WrapInTurn at h
  rw [if_pos ho] at h
  have := h w hw
  rw [hk, k0 ho]
  convert this using 2
  push_cast; ring

private theorem entered {f : Frame ℝ} {c q : Coord ℝ} {k : ℝ × ℝ → Except TransformError (Coord ℝ)}
    (ok : (prepare_forward f c.x c.y >>= k) = .ok q) : ∃ lam phi, prepare_forward f c.x c.y = .ok (lam, phi) ∧ k (lam, phi) = .ok q := by
  cases hp : prepare_forward f c.x c.y with
  | error e => rw [hp] at ok; cases ok
  | ok p => rw [hp] at ok; exact ⟨p.1, p.2, rfl, ok⟩

/-- The inverse of `longlat`, written with the way out of its frame. -/
theorem z2_wrap_longlat_inverse (self : LongLat ℝ) (q : Coord ℝ) : self.inverse q = .ok
    ⟨(finish_angular self.frame q.x q.y).1, (finish_angular self.frame q.x q.y).2, self.frame.vto_meter * q.z - self.frame.z0, q.t⟩ := by
  unfold LongLat.inverse finish_angular
  by_cases h1 : self.frame.over = true <;> by_cases h2 : self.frame.geoc = true <;>
    simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> rfl

/-- `longlat`. -/
theorem z2_wrap_longlat (self : LongLat ℝ) (c q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1) (ok : self.forward c = .ok q) :
    ∃ d, self.inverse q = .ok d ∧ Z2WrapBack self.frame (0 - self.frame.from_greenwich - self.frame.lam0) c d := by
  unfold LongLat.forward at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered ok
  cases ok
  obtain ⟨m, hm, m0⟩ := z2_wrap_moves self.frame.lon_wrap lam
  have b := z2_wrap_frame_back self.frame c _ lam phi m hr hp
    (z2_wrap_still self.frame c 0 lam phi m hr hp (by simpa only [zero_add] using m0))
  refine ⟨_, z2_wrap_longlat_inverse self _, ?_⟩
  simp only [hm, num_mul, num_add, num_sub, ← mul_assoc, hv, one_mul, add_sub_cancel_right]
  exact b

/-- `geogoffset`, whatever the offsets. -/
theorem z2_wrap_geogoffset (a : Gen.projections.affine.Affine ℝ) (ha : a.angular = true) (hfw : a.forward = .identity)
    (hrv : a.reverse = some .identity) (ht : a.off.t = 0) (c q : Coord ℝ) (hr : a.frame.prepare = .Run)
    (hv : a.frame.vto_meter * a.frame.vfr_meter = 1) (ok : a.forward' c = .ok q) :
    ∃ d, a.inverse q = .ok d ∧ Z2WrapBack a.frame (a.off.x - a.frame.from_greenwich - a.frame.lam0) c d := by
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  unfold Gen.projections.affine.Affine.forward' Gen.projections.affine.Affine.forward_angular Gen.projections.affine.Affine.forward_raw at ok
  simp only [ha, if_true] at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered ok
  cases ok
  obtain ⟨m, hm, m0⟩ := z2_wrap_moves a.frame.lon_wrap (a.off.x + lam)
  have b := z2_wrap_frame_back a.frame c _ lam phi m hr hp (z2_wrap_still a.frame c a.off.x lam phi m hr hp m0)
  refine ⟨_, ?_, b⟩
  unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw
  simp only [ha, if_true, hrv, hfw, Gen.projections.affine.apply_reverse, Gen.projections.affine.apply_forward,
    Gen.projections.affine.Coeffs.identity, num_add, num_sub, num_mul, zl, ol, ht, zero_mul, add_zero, zero_add, one_mul, sub_zero, hm,
    add_sub_cancel_left, add_sub_cancel_right, ← mul_assoc, hv, bind, Except.bind, pure, Except.pure]
  rw [show a.off.x + lam + 2 * π * m - a.off.x = lam + 2 * π * m by ring]
  rfl

/-- `geoc`: the geodetic latitude comes back from pole to pole. -/
theorem z2_wrap_geoc (self : Gen.projections.spheroid.Geoc ℝ) (c q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1) (e0 : 0 < self.frame.earth.one_es) (e1 : self.frame.earth.one_es ≤ 1)
    (ok : self.forward c = .ok q) :
    ∃ d, self.inverse q = .ok d ∧ Z2WrapBack self.frame (0 - self.frame.from_greenwich - self.frame.lam0) c d := by
  unfold Gen.projections.spheroid.Geoc.forward at ok
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false] at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered ok
  cases ok
  obtain ⟨m, hm, m0⟩ := z2_wrap_moves self.frame.lon_wrap lam
  have b := z2_wrap_frame_back self.frame c _ lam phi m hr hp
    (z2_wrap_still self.frame c 0 lam phi m hr hp (by simpa only [zero_add] using m0))
  refine ⟨_, ?_, b⟩
  unfold Gen.projections.spheroid.Geoc.inverse finish_angular
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, z2_wrap_geographic_there phi _ e0 e1, hm, num_mul, num_add, num_sub,
    ← mul_assoc, hv, one_mul, add_sub_cancel_right]
  by_cases h1 : self.frame.over = true <;> by_cases h2 : self.frame.geoc = true <;>
    simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> rfl

/-- `molodensky` with a null shift, standard or abridged: where both ways answer. -/
theorem z2_wrap_molodensky_null (p : Params) (frame : Frame ℝ) (step : Step ℝ) (built : datum_ops.molodensky p frame = .ok step)
    (hx : datum_ops.required_number (α := ℝ) p "dx" = .ok 0) (hy : datum_ops.required_number (α := ℝ) p "dy" = .ok 0)
    (hz : datum_ops.required_number (α := ℝ) p "dz" = .ok 0) (ha : datum_ops.required_number (α := ℝ) p "da" = .ok 0)
    (hf : datum_ops.required_number (α := ℝ) p "df" = .ok 0) (hr : frame.prepare = .Run) (hv : frame.vto_meter * frame.vfr_meter = 1)
    (c q d : Coord ℝ) (ok : step.forward c = .ok q) (back : step.inverse q = .ok d) :
    Z2WrapBack frame (0 - frame.from_greenwich - frame.lam0) c d := by
  obtain ⟨i1, i2, i3⟩ := datum_ops.molodensky_null_inverse_final p frame step built hx hy hz ha hf q d back
  obtain ⟨dx, dy, dz, da, df, form, sw, ex, ey, ez, ea, ef, -, -, rfl⟩ := datum_ops.molodensky_built p frame step built
  obtain rfl : (0 : ℝ) = dx := Except.ok.inj (hx.symm.trans ex)
  obtain rfl : (0 : ℝ) = dy := Except.ok.inj (hy.symm.trans ey)
  obtain rfl : (0 : ℝ) = dz := Except.ok.inj (hz.symm.trans ez)
  obtain rfl : (0 : ℝ) = da := Except.ok.inj (ha.symm.trans ea)
  obtain rfl : (0 : ℝ) = df := Except.ok.inj (hf.symm.trans ef)
  change datum_ops.Molodensky.forward ⟨frame, 0, 0, 0, 0, 0, form⟩ c = .ok q at ok
  obtain ⟨lam, phi, dlam, dphi, dh, hp, hdel, e1, e2, e3, e4⟩ := datum_ops.Molodensky.forward_adds _ c q ok
  obtain ⟨n1, n2, n3⟩ := datum_ops.Molodensky.deltas_null _ lam phi c.z dlam dphi dh rfl rfl rfl rfl rfl hdel
  subst n1 n2 n3
  change prepare_forward frame c.x c.y = .ok (lam, phi) at hp
  obtain ⟨m, hm, m0⟩ := z2_wrap_moves frame.lon_wrap lam
  have b := z2_wrap_frame_back frame c _ lam phi m hr hp
    (z2_wrap_still frame c 0 lam phi m hr hp (by simpa only [zero_add] using m0))
  have qx : q.x = lam + 2 * π * m := by rw [e1, add_zero]; exact hm
  have qz : d.z = c.z := by
    rw [i2, e3, add_zero]
    show frame.vto_meter * (frame.vfr_meter * (c.z + frame.z0)) - frame.z0 = c.z
    rw [← mul_assoc, hv, one_mul, add_sub_cancel_right]
  have qy : q.y = phi := by rw [e2, add_zero]
  rw [← qx, ← qy, ← i1] at b
  obtain ⟨x, y, z, t⟩ := d
  rw [← qz, ← e4, ← i3] at b
  exact b

/-- A grid or a deformation in its frame, for a bare step that finds its point back, whole turns away, from any turn of the longitude: the
frame adds nothing to that. Under `+over` the longitude is in the turn that the bare step chose. -/
theorem z2_wrap_framed (self : framed.Framed ℝ) (c q : Coord ℝ) (hv : self.frame.vto_meter * self.frame.vfr_meter = 1)
    (hr : self.frame.prepare = .Run) (hi : self.inner.input_kind = .Angular) (hout : self.inner.output_kind = .Angular)
    (hu : ∀ a b (k : ℤ), self.inner.forward a = .ok b → ∃ j : ℤ, self.inner.inverse { b with x := b.x + 2 * π * k } =
      .ok { a with x := a.x + 2 * π * j } ∧ (k = 0 → j = 0))
    (ok : self.forward c = .ok q) :
    ∃ d, self.inverse q = .ok d ∧ (∃ k : ℤ, d.x = c.x + 2 * π * k) ∧ (self.frame.over = false → |d.x| < π + 1.0e-12) ∧
      (self.frame.over = false ∧ |c.x| < π - 1.0e-12 ∨ self.frame.over = true ∧ self.frame.lon_wrap = none → d.x = c.x) ∧
      (∃ t, latitude_gate c.y = .ok t ∧ d.y = z2_wrap_lat_out self.frame (z2_wrap_lat_in self.frame t)) ∧ d.z = c.z ∧ d.t = c.t := by
  unfold framed.Framed.forward framed.Framed.enter_forward at ok
  simp only [hi, num_isNan, ne_eq, not_true_eq_false, Bool.false_eq_true, or_self, if_false] at ok
  cases hp : prepare_forward self.frame c.x c.y with
  | error e => rw [hp] at ok; cases ok
  | ok p =>
  obtain ⟨lam, phi⟩ := p
  simp only [hp, bind, Except.bind, pure, Except.pure] at ok
  cases hb : self.inner.forward { c with x := lam, y := phi } with
  | error e => rw [hb] at ok; cases ok
  | ok b =>
  rw [hb] at ok
  cases ok
  obtain ⟨k, hk, k0⟩ := z2_wrap_moves self.frame.lon_wrap b.x
  obtain ⟨j, hj, j0⟩ := hu _ b k hb
  have e : self.enter_inverse (self.leave_forward b) = { b with x := b.x + 2 * π * k } := by
    unfold framed.Framed.enter_inverse framed.Framed.leave_forward
    simp only [hout, num_add, num_mul, num_sub, hk, ← mul_assoc, hv, one_mul, add_sub_cancel_right]
  have free : self.frame.lon_wrap = none → j = 0 := fun h => j0 (k0 (by simp [h]))
  by_cases hover : self.frame.over = true ∧ self.frame.lon_wrap ≠ none
  · obtain ⟨-, ⟨k', hk', -⟩, -, t, ht, hphi⟩ := z2_wrap_enter self.frame c.x c.y lam phi hr hp
    obtain ⟨i, hi', -⟩ := z2_wrap_leave self.frame c.x phi (k' + j)
    rw [show c.x - self.frame.from_greenwich - self.frame.lam0 + 2 * π * ((k' + j : ℤ) : ℝ) = lam + 2 * π * j by
      rw [hk']; push_cast; ring] at hi'
    refine ⟨⟨c.x + 2 * π * i, z2_wrap_lat_out self.frame phi, c.z, c.t⟩, ?_, ⟨i, rfl⟩, by simp [hover.1], ?_, ⟨t, ht, by rw [hphi]⟩, rfl, rfl⟩
    · unfold framed.Framed.inverse
      rw [e, hj]
      unfold framed.Framed.leave_inverse
      simp only [hi, ne_eq, not_true_eq_false, if_false, bind, Except.bind, pure, Except.pure, id_run, id_pure, hi']
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rw [hover.1] at h; cases h
      · exact absurd h hover.2
  · have b' := z2_wrap_frame_back self.frame c 0 lam phi j hr hp (fun ho _ => free (by
      by_contra h; exact hover ⟨ho, h⟩))
    refine ⟨_, ?_, b'.turns, b'.range, fun h => b'.exact ?_, b'.lat, rfl, rfl⟩
    · unfold framed.Framed.inverse
      rw [e, hj]
      unfold framed.Framed.leave_inverse
      simp only [hi, ne_eq, not_true_eq_false, if_false, bind, Except.bind, pure, Except.pure, id_run, id_pure]
    · unfold Z2WrapInTurn
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [h1] using h2
      · simp [h1, h2]

/-! ## `vertoffset` -/

/-- `adjlon` of two names of a longitude: one turn apart at most, and the same when one of them is off the edge of `(-π, π)`. -/
theorem z2_wrap_adjlon_names (l : ℝ) (n : ℤ) : ∃ k : ℤ, angle.adjlon (l + 2 * π * n) = angle.adjlon l + 2 * π * k ∧ |k| ≤ 1 ∧
    (|angle.adjlon l| < π - 1.0e-12 → k = 0) ∧ (n = 0 → k = 0) := by
  obtain ⟨i, hi⟩ := angle.adjlon_congr l
  obtain ⟨j, hj⟩ := angle.adjlon_congr (l + 2 * π * n)
  have r := angle.adjlon_range l
  have s := angle.adjlon_range (l + 2 * π * n)
  have e : angle.adjlon (l + 2 * π * n) = angle.adjlon l + 2 * π * ((n + i - j : ℤ) : ℝ) := by rw [hj, hi]; push_cast; ring
  rw [e] at s
  refine ⟨n + i - j, e, ?_, fun h => z2_wrap_zero_turns 0 _ _ (by simpa using h) (by simpa using s), ?_⟩
  · rw [abs_lt] at r s
    have p3 := pi_gt_three
    norm_num [-Int.cast_sub, -Int.cast_add] at r s
    have up : ((n + i - j : ℤ) : ℝ) < 2 := by nlinarith
    have lo : (-2 : ℝ) < ((n + i - j : ℤ) : ℝ) := by nlinarith
    have a1 : n + i - j < 2 := by exact_mod_cast up
    have a2 : -2 < n + i - j := by exact_mod_cast lo
    rw [abs_le]; omega
  · intro h
    subst h
    have z : 2 * π * ((0 + i - j : ℤ) : ℝ) = 0 := by
      have : angle.adjlon (l + 2 * π * ((0 : ℤ) : ℝ)) = angle.adjlon l := by simp
      rw [this] at e; linarith
    have hp := pi_pos
    rcases mul_eq_zero.mp z with h | h
    · linarith
    · exact_mod_cast h

/-- The offset at two names of a longitude: the slope over `k` turns apart, `k` being 0 or 1 either way when there is a wrap. -/
theorem z2_wrap_vertoffset_names (self : Gen.projections.affine.VertOffset ℝ) (phi lam : ℝ) (n : ℤ)
    (h0 : self.frame.lon_wrap = none → n = 0) : ∃ k : ℤ,
      self.offset phi (lam + 2 * π * n) = self.offset phi lam + self.slope_lon * self.nu0 * (2 * π * k) * cos phi ∧ |k| ≤ 1 ∧
      (|angle.adjlon lam| < π - 1.0e-12 → k = 0) ∧ (n = 0 → k = 0) := by
  by_cases hs : self.frame.lon_wrap.isSome = true
  · obtain ⟨k, hk, k1, k2, k3⟩ := z2_wrap_adjlon_names lam n
    refine ⟨k, ?_, k1, k2, k3⟩
    unfold Gen.projections.affine.VertOffset.offset
    simp only [hs, if_true, num_mul, num_add, num_sub, num_cos, hk]
    ring
  · have z := h0 (by simpa using hs)
    subst z
    exact ⟨0, by simp, by simp, fun _ => rfl, fun _ => rfl⟩

/-- `vertoffset`, without any condition, `+over` or not: the point comes back with its longitude whole turns away, and its height off by the
slope in longitude over `k` turns. `k` is -1, 0 or 1, and not 0 only when there is a wrap and the longitude from `+lon_0` is within `1e-12`
rad of the opposite meridian; with `+over`, not even there when the longitude was in the turn of the wrap. -/
theorem z2_wrap_vertoffset (self : Gen.projections.affine.VertOffset ℝ) (c q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1) (ok : self.forward c = .ok q) :
    ∃ lam phi d, ∃ k : ℤ, prepare_forward self.frame c.x c.y = .ok (lam, phi) ∧ self.inverse q = .ok d ∧
      Z2WrapBack self.frame (self.frame.lam0 - self.frame.from_greenwich - self.frame.lam0) c { d with z := c.z } ∧
      d.z = c.z - self.slope_lon * self.nu0 * (2 * π * k) * cos phi ∧ |k| ≤ 1 ∧
      (|angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0)| < π - 1.0e-12 → k = 0) ∧
      (self.frame.over = true → Z2WrapInTurn self.frame (self.frame.lam0 - self.frame.from_greenwich - self.frame.lam0) c.x → k = 0) ∧
      (self.frame.lon_wrap = none → k = 0) := by
  unfold Gen.projections.affine.VertOffset.forward at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered ok
  cases ok
  obtain ⟨-, ⟨u, hu, -⟩, hl, -⟩ := z2_wrap_enter self.frame c.x c.y lam phi hr hp
  obtain ⟨m, hm, m0⟩ := z2_wrap_moves self.frame.lon_wrap (lam + self.frame.lam0)
  have free (h : self.frame.lon_wrap = none) : m = 0 := m0 (by simp [h])
  obtain ⟨n, hn, n0, n1⟩ : ∃ n : ℤ, (if ¬ self.frame.over = true then angle.adjlon (lam + 2 * π * m) else lam + 2 * π * m) =
      lam + 2 * π * n ∧ (self.frame.over = true → n = m) ∧ (m = 0 → n = 0) := by
    cases ho : self.frame.over
    · have self_ : angle.adjlon lam = lam := by rw [angle.adjlon_eq, if_pos (hl ho)]
      obtain ⟨n, hn, -, -, h⟩ := z2_wrap_adjlon_names lam m
      exact ⟨n, by simp [hn, self_], by simp, h⟩
    · exact ⟨m, by simp, fun _ => rfl, fun h => h⟩
  have still := z2_wrap_still self.frame c self.frame.lam0 lam phi m hr hp (by simpa only [add_comm] using m0)
  have b := z2_wrap_frame_back self.frame c (self.frame.lam0 - self.frame.from_greenwich - self.frame.lam0) lam phi n hr hp
    (fun ho h => by rw [n0 ho]; exact still ho h)
  obtain ⟨k, hk, k1, k2, k3⟩ := z2_wrap_vertoffset_names self phi lam n (fun h => n1 (free h))
  refine ⟨lam, phi, ⟨(finish_angular self.frame (lam + 2 * π * n) phi).1, (finish_angular self.frame (lam + 2 * π * n) phi).2,
    c.z - self.slope_lon * self.nu0 * (2 * π * k) * cos phi, c.t⟩, k, hp, ?_, b, rfl, k1, fun h => ?_, fun ho h => ?_, fun h => k3 (n1 (free h))⟩
  · unfold Gen.projections.affine.VertOffset.inverse
    simp only [num_mul, num_add, num_sub, hm]
    rw [show lam + self.frame.lam0 + 2 * π * m - self.frame.lam0 = lam + 2 * π * m by ring]
    have fin : ∀ l p, Gen.projections.affine.finish_angular self.frame l p = finish_angular self.frame l p := fun _ _ => rfl
    have z (o : ℝ) : self.frame.vto_meter * (self.frame.vfr_meter * (c.z + o + self.frame.z0)) - self.frame.z0 = c.z + o := by
      rw [← mul_assoc, hv, one_mul, add_sub_cancel_right]
    have off : c.z + self.offset phi lam - self.offset phi (lam + 2 * π * n) = c.z - self.slope_lon * self.nu0 * (2 * π * k) * cos phi := by
      rw [hk]; ring
    by_cases ho : self.frame.over = true
    · simp only [ho, not_true_eq_false, if_false] at hn ⊢
      simp only [hn, z, off, fin]; rfl
    · have ho' : self.frame.over = false := by simpa using ho
      simp only [ho', Bool.false_eq_true, not_false_eq_true, if_true] at hn ⊢
      simp only [hn, z, off, fin]; rfl
  · apply k2
    have e := angle.adjlon_add_turns _ u h
    obtain ⟨i, hi⟩ := angle.adjlon_congr (c.x - self.frame.from_greenwich - self.frame.lam0)
    have same : angle.adjlon lam = angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0) := by
      rw [← angle.adjlon_add_turns _ (i + u) h, hu]
      congr 1
      rw [hi]; push_cast; ring
    rw [same]; exact h
  · exact k3 (by rw [n0 ho]; exact still ho h)

/-- Hence the whole point of `vertoffset`, height included, with or without `+over`, when there is no slope in longitude, no wrap, or a
longitude farther than `1e-12` rad from the meridian opposite to `+lon_0`. -/
theorem z2_wrap_vertoffset_back (self : Gen.projections.affine.VertOffset ℝ) (c q : Coord ℝ) (hr : self.frame.prepare = .Run)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1)
    (hs : self.slope_lon = 0 ∨ self.frame.lon_wrap = none ∨
      |angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0)| < π - 1.0e-12 ∨
      (self.frame.over = true ∧ Z2WrapInTurn self.frame (self.frame.lam0 - self.frame.from_greenwich - self.frame.lam0) c.x))
    (ok : self.forward c = .ok q) :
    ∃ d, self.inverse q = .ok d ∧
      Z2WrapBack self.frame (self.frame.lam0 - self.frame.from_greenwich - self.frame.lam0) c d := by
  obtain ⟨lam, phi, d, k, hp, hi, b, hz, -, k1, k2, k3⟩ := z2_wrap_vertoffset self c q hr hv ok
  refine ⟨d, hi, b.turns, b.range, b.exact, b.lat, ?_, b.time⟩
  rw [hz]
  rcases hs with h | h | h | ⟨ho, h⟩
  · rw [h]; ring
  · rw [k3 h]; simp
  · rw [k1 h]; simp
  · rw [k2 ho h]; simp

end ProjModel
