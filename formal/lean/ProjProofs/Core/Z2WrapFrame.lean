import ProjProofs.Core.Z1Wrap

/-! # `+lon_wrap`, `+over`, `+geoc`: what a frame gives back, for every point it accepts

`prepare_forward` and `finish_angular` with no condition on the longitude, the wrap or the flags. The longitude comes back a whole number
of turns away, in the turn where the inverse writes; it is the same one when it was in that turn. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- In a turn around `c` a longitude has one name, the `1e-12` radian that `adjlon` lets pass included. -/
theorem z2_wrap_zero_turns (c a : ℝ) (k : ℤ) (h1 : |a - c| < π - 1.0e-12) (h2 : |a + 2 * π * k - c| < π + 1.0e-12) : k = 0 := by
  have hp := pi_pos
  rw [abs_lt] at h1 h2
  norm_num at h1 h2
  have up : (k : ℝ) < 1 := by nlinarith
  have lo : (-1 : ℝ) < k := by nlinarith
  have a1 : k < 1 := by exact_mod_cast up
  have a2 : -1 < k := by exact_mod_cast lo
  omega

/-- What `+geoc` makes of the latitude on the way in. -/
noncomputable def z2_wrap_lat_in (f : Frame ℝ) (t : ℝ) : ℝ := if f.geoc = true then geocentric_to_geographic t f.factor_one_es else t

/-- What `+geoc` makes of the latitude on the way out. -/
noncomputable def z2_wrap_lat_out (f : Frame ℝ) (phi : ℝ) : ℝ := if f.geoc = true then geographic_to_geocentric phi f.factor_one_es else phi

/-- Everything `prepare_forward` says when it answers. -/
theorem z2_wrap_enter (f : Frame ℝ) (x y lam phi : ℝ) (hr : f.prepare = .Run) (ok : prepare_forward f x y = .ok (lam, phi)) :
    |x| ≤ 10 ∧ (∃ k : ℤ, lam = x - f.from_greenwich - f.lam0 + 2 * π * k ∧ (f.over = true → k = 0)) ∧
      (f.over = false → |lam| < π + 1.0e-12) ∧ ∃ t, latitude_gate y = .ok t ∧ phi = z2_wrap_lat_in f t := by
  have pi10 : π ≤ 10 := by linarith [pi_lt_four]
  unfold prepare_forward at ok
  simp only [num_isFinite, not_true, or_self, if_false, hr, reduceCtorEq, num_abs, num_gt, num_pi, num_sub, num_ofScientific] at ok
  cases hl : latitude_gate y with
  | error e => rw [hl] at ok; cases ok
  | ok t =>
    rw [hl] at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    have ten : |x| ≤ 10 := by
      by_contra h
      have h1 : π < |x| := lt_of_le_of_lt pi10 (not_le.mp h)
      have h2 : (10.0 : ℝ) < |x| := by norm_num; exact not_le.mp h
      simp only [h1, h2, if_true] at ok
      cases ok
    have ten' : ¬ (10.0 : ℝ) < |x| := by norm_num; exact ten
    obtain ⟨i, hi⟩ := angle.adjlon_congr x
    obtain ⟨j, hj⟩ := angle.adjlon_congr (x - f.from_greenwich - f.lam0)
    obtain ⟨j', hj'⟩ := angle.adjlon_congr (angle.adjlon x - f.from_greenwich - f.lam0)
    have r1 := angle.adjlon_range (x - f.from_greenwich - f.lam0)
    have r2 := angle.adjlon_range (angle.adjlon x - f.from_greenwich - f.lam0)
    have lat : ∀ b : ℝ, (if f.geoc = true then geocentric_to_geographic t f.factor_one_es else t) = z2_wrap_lat_in f t := fun _ => rfl
    refine ⟨ten, ?_, ?_, t, rfl, ?_⟩
    · cases ho : f.over
      · by_cases p : π < |x| <;> by_cases g : f.geoc = true <;>
          simp only [p, ten', ho, g, if_true, if_false, Bool.false_eq_true, not_false_eq_true, Except.ok.injEq, Prod.mk.injEq] at ok
        · exact ⟨-i - j', by rw [← ok.1, hj', hi]; push_cast; ring, by simp⟩
        · exact ⟨-i - j', by rw [← ok.1, hj', hi]; push_cast; ring, by simp⟩
        · exact ⟨-j, by rw [← ok.1, hj]; push_cast; ring, by simp⟩
        · exact ⟨-j, by rw [← ok.1, hj]; push_cast; ring, by simp⟩
      · by_cases p : π < |x| <;> by_cases g : f.geoc = true <;>
          simp only [p, ten', ho, g, if_true, if_false, Bool.false_eq_true, not_true_eq_false, Except.ok.injEq, Prod.mk.injEq] at ok <;>
          exact ⟨0, by rw [← ok.1]; simp, fun _ => rfl⟩
    · intro ho
      by_cases p : π < |x| <;> by_cases g : f.geoc = true <;>
        simp only [p, ten', ho, g, if_true, if_false, Bool.false_eq_true, not_false_eq_true, Except.ok.injEq, Prod.mk.injEq] at ok <;>
        rw [← ok.1] <;> assumption
    · unfold z2_wrap_lat_in
      by_cases p : π < |x| <;> by_cases g : f.geoc = true <;> by_cases ho : f.over = true <;>
        simp only [p, ten', ho, g, if_true, if_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, Except.ok.injEq,
          Prod.mk.injEq] at ok ⊢ <;> exact ok.2.symm

/-- `finish_angular` on the longitude a place has in the frame, a whole number of turns away or not. -/
theorem z2_wrap_leave (f : Frame ℝ) (x phi : ℝ) (k : ℤ) :
    ∃ j : ℤ, finish_angular f (x - f.from_greenwich - f.lam0 + 2 * π * k) phi = (x + 2 * π * j, z2_wrap_lat_out f phi) ∧
      (f.over = true → j = k) ∧ (f.over = false → |x + 2 * π * j| < π + 1.0e-12) := by
  have e : x - f.from_greenwich - f.lam0 + 2 * π * k + f.from_greenwich + f.lam0 = x + 2 * π * k := by ring
  obtain ⟨i, hi⟩ := angle.adjlon_congr (x + 2 * π * k)
  have r := angle.adjlon_range (x + 2 * π * k)
  unfold finish_angular z2_wrap_lat_out
  cases ho : f.over
  · refine ⟨k - i, ?_, by simp, fun _ => ?_⟩
    · by_cases g : f.geoc = true <;>
        simp only [g, e, num_add, id_run, id_pure, Bool.false_eq_true, not_false_eq_true, if_true, if_false, hi, Prod.mk.injEq, and_true] <;>
        (push_cast; ring)
    · rw [hi] at r
      rwa [show x + 2 * π * ((k - i : ℤ) : ℝ) = x + 2 * π * k - 2 * π * i by push_cast; ring]
  · refine ⟨k, ?_, fun _ => rfl, by simp⟩
    by_cases g : f.geoc = true <;> simp only [g, e, num_add, id_run, id_pure, not_true_eq_false, if_true, if_false, Bool.false_eq_true]

/-- The longitude `x` is in the turn where the inverse writes. Without `+over` that is `(-π, π)`. With `+over` it is the turn of `+lon_wrap`
for `x + s`, the longitude the step writes before the wrap, and every longitude when there is no wrap. -/
def Z2WrapInTurn (f : Frame ℝ) (s x : ℝ) : Prop :=
  if f.over = true then ∀ w, f.lon_wrap = some w → |x + s - w| < π else |x| < π - 1.0e-12

/-- `d` is what comes back for `c` after a step and its inverse: the longitude up to whole turns, in `(-π, π)` without `+over` and the
same one when it was in the turn of `Z2WrapInTurn`; the latitude through the gate of the poles and `+geoc` there and back; height and time
as they were. -/
structure Z2WrapBack (f : Frame ℝ) (s : ℝ) (c d : Coord ℝ) : Prop where
  turns : ∃ k : ℤ, d.x = c.x + 2 * π * k
  range : f.over = false → |d.x| < π + 1.0e-12
  exact : Z2WrapInTurn f s c.x → d.x = c.x
  lat : ∃ t, latitude_gate c.y = .ok t ∧ d.y = z2_wrap_lat_out f (z2_wrap_lat_in f t)
  height : d.z = c.z
  time : d.t = c.t

/-- The wrap moves a longitude by whole turns, by none when it was in its turn. -/
theorem z2_wrap_moves (w : Option ℝ) (l : ℝ) :
    ∃ m : ℤ, wrap_longitude w l = l + 2 * π * m ∧ ((∀ c, w = some c → |l - c| < π) → m = 0) := by
  obtain ⟨m, hm⟩ := z1_wrap_turns w l
  refine ⟨m, hm, fun h => ?_⟩
  have e := z1_wrap_inside w l h
  rw [hm] at e
  have : 2 * π * (m : ℝ) = 0 := by linarith
  have hp := pi_pos
  have : (m : ℝ) = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  exact_mod_cast this

/-- In and out of a frame, whatever number `m` of turns the longitude was moved by in between, none when a longitude in its turn had
`+over`. -/
theorem z2_wrap_frame_back (f : Frame ℝ) (c : Coord ℝ) (s lam phi : ℝ) (m : ℤ) (hr : f.prepare = .Run)
    (ok : prepare_forward f c.x c.y = .ok (lam, phi)) (hm : f.over = true → Z2WrapInTurn f s c.x → m = 0) :
    Z2WrapBack f s c ⟨(finish_angular f (lam + 2 * π * m) phi).1, (finish_angular f (lam + 2 * π * m) phi).2, c.z, c.t⟩ := by
  obtain ⟨-, ⟨k, hk, k0⟩, -, t, ht, hp⟩ := z2_wrap_enter f c.x c.y lam phi hr ok
  obtain ⟨j, hj, j1, j2⟩ := z2_wrap_leave f c.x phi (k + m)
  rw [show lam + 2 * π * m = c.x - f.from_greenwich - f.lam0 + 2 * π * ((k + m : ℤ) : ℝ) by rw [hk]; push_cast; ring, hj]
  refine ⟨⟨j, rfl⟩, j2, fun h => ?_, ⟨t, ht, by rw [hp]⟩, rfl, rfl⟩
  have j0 : j = 0 := by
    cases ho : f.over
    · unfold Z2WrapInTurn at h
      rw [ho] at h
      simp only [Bool.false_eq_true, if_false] at h
      exact z2_wrap_zero_turns 0 c.x j (by simpa using h) (by simpa using j2 ho)
    · rw [j1 ho, k0 ho, hm ho h]; rfl
  simp [j0]

/-! ## The latitude -/

/-- Geographic to geocentric and back: the same latitude, from pole to pole. -/
theorem z2_wrap_geographic_there (phi e : ℝ) (h0 : 0 < e) (h1 : e ≤ 1) :
    geocentric_to_geographic (geographic_to_geocentric phi e) e = phi := by
  have hp := pi_gt_three
  by_cases h2 : e = 1
  · simp [geocentric_to_geographic, geographic_to_geocentric, h2, one_lit]
  by_cases far : π / 2 - 1.0e-9 < phi ∨ phi < -(π / 2 - 1.0e-9)
  · have a : geographic_to_geocentric phi e = phi := by
      simp only [geographic_to_geocentric, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_ofScientific]
      rw [if_pos (Or.inl far)]
    rw [a]
    simp only [geocentric_to_geographic, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_ofScientific]
    rw [if_pos (Or.inl far)]
  · push Not at far
    obtain ⟨b1, b2⟩ := far
    have g : (0 : ℝ) < 1.0e-9 := by norm_num
    have hphi : arctan (tan phi) = phi := arctan_tan (by linarith) (by linarith)
    have a : geographic_to_geocentric phi e = arctan (e * tan phi) := by
      simp only [geographic_to_geocentric, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, one_lit, h2, or_false, num_atan, num_mul,
        num_tan, num_ofScientific]
      rw [if_neg (by push Not; exact ⟨b1, b2⟩)]
    have near : -(π / 2 - 1.0e-9) ≤ arctan (e * tan phi) ∧ arctan (e * tan phi) ≤ π / 2 - 1.0e-9 := by
      rcases le_total 0 phi with hs | hs
      · have t0 : 0 ≤ tan phi := tan_nonneg_of_nonneg_of_le_pi_div_two hs (by linarith)
        have a0 : 0 ≤ arctan (e * tan phi) := arctan_nonneg.mpr (by positivity)
        have := arctan_mono (show e * tan phi ≤ tan phi by nlinarith)
        rw [hphi] at this
        constructor <;> linarith
      · have t0 : tan phi ≤ 0 := tan_nonpos_of_nonpos_of_neg_pi_div_two_le hs (by linarith)
        have a0 : arctan (e * tan phi) ≤ 0 := by
          rw [← arctan_zero]; exact arctan_mono (by nlinarith)
        have := arctan_mono (show tan phi ≤ e * tan phi by nlinarith)
        rw [hphi] at this
        constructor <;> linarith
    rw [a]
    simp only [geocentric_to_geographic, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, one_lit, h2, or_false, num_atan, num_tan,
      num_div, num_ofScientific]
    rw [if_neg (by push Not; exact ⟨near.2, near.1⟩), tan_arctan, mul_div_cancel_left₀ _ h0.ne', hphi]

private theorem back_pos (t e : ℝ) (h0 : 0 < e) (h1 : e ≤ 1) (h2 : e ≠ 1) (s0 : 0 ≤ t) (s1 : t ≤ π / 2 - 1.0e-9) :
    |geographic_to_geocentric (arctan (tan t / e)) e - t| ≤ 1e-9 * ((1 + 1e-9) / e - 1) ∧
      (arctan (tan t / e) ≤ π / 2 - 1.0e-9 → geographic_to_geocentric (arctan (tan t / e)) e = t) := by
  have hp := pi_gt_three
  have g : (0 : ℝ) < 1.0e-9 := by norm_num
  have ht : arctan (tan t) = t := arctan_tan (by linarith) (by linarith)
  have t0 : 0 ≤ tan t := tan_nonneg_of_nonneg_of_le_pi_div_two s0 (by linarith)
  have a0 : 0 ≤ arctan (tan t / e) := arctan_nonneg.mpr (by positivity)
  have bound : 0 ≤ (1e-9 : ℝ) * ((1 + 1e-9) / e - 1) := by
    have : 1 ≤ (1 + 1e-9) / e := by rw [le_div_iff₀ h0]; linarith
    have : 0 ≤ (1 + 1e-9) / e - 1 := by linarith
    positivity
  by_cases c : arctan (tan t / e) ≤ π / 2 - 1.0e-9
  · have : geographic_to_geocentric (arctan (tan t / e)) e = t := by
      simp only [geographic_to_geocentric, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, one_lit, h2, or_false, num_atan, num_mul,
        num_tan, num_ofScientific]
      rw [if_neg (by push Not; exact ⟨c, by linarith⟩), tan_arctan, mul_div_cancel₀ _ h0.ne', ht]
    exact ⟨by rw [this, sub_self, abs_zero]; exact bound, fun _ => this⟩
  · refine ⟨?_, fun h => absurd h c⟩
    push Not at c
    have same : geographic_to_geocentric (arctan (tan t / e)) e = arctan (tan t / e) := by
      simp only [geographic_to_geocentric, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_ofScientific]
      rw [if_pos (Or.inl (Or.inl c))]
    have up := arctan_lt_pi_div_two (tan t / e)
    obtain ⟨phi, hphi⟩ : ∃ p, p = arctan (tan t / e) := ⟨_, rfl⟩
    rw [same, ← hphi]
    rw [← hphi] at c up
    have tphi : tan phi = tan t / e := by rw [hphi, tan_arctan]
    obtain ⟨v, hv⟩ : ∃ v, v = π / 2 - phi := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = π / 2 - t := ⟨_, rfl⟩
    have v0 : 0 < v := by linarith
    have v1 : v < 1e-9 := by norm_num at c ⊢; linarith
    have cosv : 1 - v ^ 2 / 2 ≤ cos v := one_sub_sq_div_two_le_cos
    have small : 1 - v ^ 2 / 2 ≥ 1 - 1e-10 := by nlinarith
    have tv : tan v ≤ (1 + 1e-9) * v := by
      rw [tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
      have := sin_le v0.le
      nlinarith
    have tphi0 : 0 < tan phi := tan_pos_of_pos_of_lt_pi_div_two (by norm_num at c; linarith) up
    have tu : tan u = tan v / e := by
      rw [hu, hv, tan_pi_div_two_sub, tan_pi_div_two_sub, tphi, inv_div]
      rw [div_right_comm, div_self h0.ne', one_div]
    have tt : 0 < tan t := by
      rw [tphi] at tphi0
      exact (div_pos_iff_of_pos_right h0).mp tphi0
    have t1 : t ≤ phi := by
      rw [hphi, ← ht]
      conv_rhs => rw [ht]
      refine arctan_mono ?_
      rw [le_div_iff₀ h0]; nlinarith
    have tpos : 0 < t := by
      rcases s0.lt_or_eq with h | h
      · exact h
      · rw [← h, tan_zero] at tt; exact absurd tt (lt_irrefl _)
    have uu : u ≤ tan u := le_tan (by linarith) (by linarith)
    rw [abs_of_nonneg (by linarith), show phi - t = u - v by rw [hu, hv]; ring]
    have k : u ≤ (1 + 1e-9) * v / e := uu.trans (by rw [tu]; exact div_le_div_of_nonneg_right tv h0.le)
    have q : 0 ≤ (1 + 1e-9) / e - 1 := by
      have : 1 ≤ (1 + 1e-9) / e := by rw [le_div_iff₀ h0]; linarith
      linarith
    calc u - v ≤ (1 + 1e-9) * v / e - v := by linarith
      _ = v * ((1 + 1e-9) / e - 1) := by ring
      _ ≤ 1e-9 * ((1 + 1e-9) / e - 1) := mul_le_mul_of_nonneg_right v1.le q

private theorem back_neg (x e : ℝ) : geographic_to_geocentric (-x) e = -geographic_to_geocentric x e := by
  simp only [geographic_to_geocentric, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, num_atan, num_mul, num_tan, num_ofScientific,
    tan_neg, mul_neg, arctan_neg]
  have sw : (π / 2 - 1.0e-9 < -x ∨ -x < -(π / 2 - 1.0e-9)) ↔ (π / 2 - 1.0e-9 < x ∨ x < -(π / 2 - 1.0e-9)) := by
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  simp only [sw]
  split_ifs <;> rfl

/-- Geocentric to geographic and back (`+geoc`): the same latitude, but for a geocentric latitude less than `1e-9` rad from a pole once
geographic and not before; that one comes back `1e-9 * ((1 + 1e-9) / e - 1)` rad away at most, `7e-12` on the Earth. -/
theorem z2_wrap_geocentric_there (t e : ℝ) (h0 : 0 < e) (h1 : e ≤ 1) :
    |geographic_to_geocentric (geocentric_to_geographic t e) e - t| ≤ 1e-9 * ((1 + 1e-9) / e - 1) ∧
      (π / 2 - 1.0e-9 < |t| ∨ |arctan (tan t / e)| ≤ π / 2 - 1.0e-9 →
        geographic_to_geocentric (geocentric_to_geographic t e) e = t) := by
  have g : (0 : ℝ) < 1.0e-9 := by norm_num
  have hp := pi_gt_three
  have bound : 0 ≤ (1e-9 : ℝ) * ((1 + 1e-9) / e - 1) := by
    have : 1 ≤ (1 + 1e-9) / e := by rw [le_div_iff₀ h0]; linarith
    have : 0 ≤ (1 + 1e-9) / e - 1 := by linarith
    positivity
  have done (h : geographic_to_geocentric (geocentric_to_geographic t e) e = t) :
      |geographic_to_geocentric (geocentric_to_geographic t e) e - t| ≤ 1e-9 * ((1 + 1e-9) / e - 1) ∧
      (π / 2 - 1.0e-9 < |t| ∨ |arctan (tan t / e)| ≤ π / 2 - 1.0e-9 →
        geographic_to_geocentric (geocentric_to_geographic t e) e = t) := ⟨by rw [h, sub_self, abs_zero]; exact bound, fun _ => h⟩
  by_cases h2 : e = 1
  · exact done (by simp [geocentric_to_geographic, geographic_to_geocentric, h2, one_lit])
  by_cases far : π / 2 - 1.0e-9 < t ∨ t < -(π / 2 - 1.0e-9)
  · refine done ?_
    have a : geocentric_to_geographic t e = t := by
      simp only [geocentric_to_geographic, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_ofScientific]
      rw [if_pos (Or.inl far)]
    rw [a]
    simp only [geographic_to_geocentric, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_ofScientific]
    rw [if_pos (Or.inl far)]
  · have a : geocentric_to_geographic t e = arctan (tan t / e) := by
      simp only [geocentric_to_geographic, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, one_lit, h2, or_false, num_atan, num_div,
        num_tan, num_ofScientific]
      rw [if_neg far]
    push Not at far
    have near : ¬ π / 2 - 1.0e-9 < |t| := not_lt.mpr (abs_le.mpr ⟨far.2, far.1⟩)
    rw [a]
    simp only [near, false_or]
    rcases le_total 0 t with s | s
    · obtain ⟨b, x⟩ := back_pos t e h0 h1 h2 s far.1
      exact ⟨b, fun h => x (le_trans (le_abs_self _) h)⟩
    · obtain ⟨b, x⟩ := back_pos (-t) e h0 h1 h2 (by linarith) (by linarith)
      simp only [tan_neg, neg_div, arctan_neg, back_neg] at b x
      refine ⟨?_, fun h => ?_⟩
      · rw [← abs_neg]; convert b using 2; ring
      · have := x (le_trans (neg_le_abs _) h)
        linarith

/-- The latitude that comes back: the same one without `+geoc`, or with it but for the last `1e-9` rad before the poles; everywhere, near
enough. -/
theorem z2_wrap_latitude (f : Frame ℝ) (s : ℝ) (c d : Coord ℝ) (b : Z2WrapBack f s c d) (h0 : 0 < f.factor_one_es) (h1 : f.factor_one_es ≤ 1) :
    |d.y - c.y| ≤ 1e-12 + 1e-9 * ((1 + 1e-9) / f.factor_one_es - 1) ∧
      (|c.y| ≤ π / 2 → f.geoc = false ∨ π / 2 - 1.0e-9 < |c.y| ∨ |arctan (tan c.y / f.factor_one_es)| ≤ π / 2 - 1.0e-9 → d.y = c.y) := by
  obtain ⟨t, ht, e⟩ := b.lat
  have bound : 0 ≤ (1e-9 : ℝ) * ((1 + 1e-9) / f.factor_one_es - 1) := by
    have : 1 ≤ (1 + 1e-9) / f.factor_one_es := by rw [le_div_iff₀ h0]; linarith
    have : 0 ≤ (1 + 1e-9) / f.factor_one_es - 1 := by linarith
    positivity
  have gate : |t - c.y| ≤ 1e-12 := by
    have p3 := pi_gt_three
    rcases le_or_gt |c.y| (π / 2) with h | h
    · rw [latitude_gate_ok c.y h] at ht
      cases ht
      norm_num
    · rcases lt_abs.mp h with p | p
      · rw [latitude_gate_north c.y p] at ht
        split_ifs at ht with q
        cases ht
        rw [abs_of_neg (by linarith)]
        norm_num at q ⊢; linarith
      · rw [latitude_gate_south c.y (by linarith)] at ht
        split_ifs at ht with q
        cases ht
        rw [abs_of_pos (by linarith)]
        norm_num at q ⊢; linarith
  obtain ⟨z1, z2⟩ := z2_wrap_geocentric_there t f.factor_one_es h0 h1
  unfold z2_wrap_lat_out z2_wrap_lat_in at e
  constructor
  · by_cases g : f.geoc = true
    · simp only [g, if_true] at e
      rw [e, show ∀ a : ℝ, a - c.y = (t - c.y) + (a - t) by intro a; ring]
      exact (abs_add_le _ _).trans (add_le_add gate z1)
    · simp only [g, if_false] at e
      rw [e]; simp only [Bool.false_eq_true, if_false]; linarith
  · intro h safe
    rw [latitude_gate_ok c.y h] at ht
    cases ht
    by_cases g : f.geoc = true
    · simp only [g, if_true] at e
      rw [e]
      rcases safe with s | s
      · rw [g] at s; cases s
      · exact z2 s
    · simp only [g, if_false] at e
      rw [e]; simp only [Bool.false_eq_true, if_false]

/-- In its turn, off the last `1e-9` rad before the poles when there is `+geoc`, the whole point comes back. -/
theorem z2_wrap_back_exact (f : Frame ℝ) (s : ℝ) (c d : Coord ℝ) (b : Z2WrapBack f s c d) (h0 : 0 < f.factor_one_es)
    (h1 : f.factor_one_es ≤ 1) (hx : Z2WrapInTurn f s c.x) (hy : |c.y| ≤ π / 2)
    (hg : f.geoc = false ∨ π / 2 - 1.0e-9 < |c.y| ∨ |arctan (tan c.y / f.factor_one_es)| ≤ π / 2 - 1.0e-9) : d = c := by
  have x := b.exact hx
  have y := (z2_wrap_latitude f s c d b h0 h1).2 hy hg
  have z := b.height
  have t := b.time
  obtain ⟨x1, y1, z1, t1⟩ := c
  obtain ⟨x2, y2, z2, t2⟩ := d
  simp only at x y z t
  rw [x, y, z, t]

end ProjModel
