import ProjProofs.Core.Z2WrapForth
import ProjProofs.Core.Z2WrapCart

/-! # The edge of a turn: which name of its meridian a longitude comes back with

`adjlon` leaves `|lon| < π + 1e-12` as it is, so a meridian within `1e-12` rad of the edge of a turn has two names there. For every longitude
that a step accepts, these theorems say which one comes back, with no condition on the longitude, the wrap or the flags. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- A longitude moved by turns that are not none into the turn around `c` was `π - 1e-12` rad from `c` at least. -/
theorem z3_turned (c a : ℝ) (k : ℤ) (h : |a + 2 * π * k - c| < π + 1.0e-12) (k0 : k ≠ 0) : π - 1.0e-12 < |a - c| := by
  have hp := pi_pos
  rw [abs_lt] at h
  norm_num at h ⊢
  rcases lt_or_gt_of_ne k0 with n | n
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt n
    have := le_abs_self (a - c)
    nlinarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast n
    have := neg_le_abs (a - c)
    nlinarith

/-- The number of turns into the turn around `c`. -/
theorem z3_turns_bound (c a : ℝ) (k : ℤ) (h : |a + 2 * π * k - c| < π + 1.0e-12) : 2 * π * |(k : ℝ)| < |a - c| + π + 1.0e-12 := by
  have e : 2 * π * |(k : ℝ)| = |2 * π * k| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [e, show 2 * π * (k : ℝ) = (a + 2 * π * k - c) - (a - c) by ring]
  have := abs_sub (a + 2 * π * k - c) (a - c)
  linarith

/-- The turns that a wrap moves a longitude by: into its turn, and none exactly when the longitude was less than `π + 1e-12` from it. -/
theorem z3_wrap_moves (w : Option ℝ) (l : ℝ) : ∃ m : ℤ, wrap_longitude w l = l + 2 * π * m ∧ (w = none → m = 0) ∧
    ∀ c, w = some c → |l + 2 * π * m - c| < π + 1.0e-12 ∧ (m = 0 ↔ |l - c| < π + 1.0e-12) := by
  cases w with
  | none => exact ⟨0, by simp [wrap_longitude], fun _ => rfl, by simp⟩
  | some c =>
    have e : wrap_longitude (some c) l = c + angle.adjlon (l - c) := by simp [wrap_longitude]
    by_cases near : |l - c| < π + 1.0e-12
    · refine ⟨0, by rw [e, angle.adjlon_eq, if_pos near]; push_cast; ring, by simp, fun c' h => ?_⟩
      cases h
      exact ⟨by simpa using near, by simp [near]⟩
    · obtain ⟨m, hm⟩ := z1_wrap_turns (some c) l
      have r := (wrap_longitude_spec c l).2
      rw [hm] at r
      refine ⟨m, hm, by simp, fun c' h => ?_⟩
      cases h
      refine ⟨r, fun h => ?_, fun h => absurd h near⟩
      subst h
      exact absurd (by simpa using r) near

/-- `x'` is the name that comes back for the longitude `x`: `k` turns away.

Without `+over` it is in the turn around 0; `k` is not 0 only when `x` is less than `1e-12` rad inside the edge of that turn or beyond it, and
then it is 1 or 2 either way. With `+over` it is in the turn of `+lon_wrap` for `x + s`, the longitude that the step writes before the wrap;
`k` is 0 exactly when `x` was in that turn, and when there is no wrap. -/
def Z3Name (f : Frame ℝ) (s x x' : ℝ) : Prop :=
  ∃ k : ℤ, x' = x + 2 * π * k ∧
    (f.over = false → |x'| < π + 1.0e-12 ∧ |k| ≤ 2 ∧ (k ≠ 0 → π - 1.0e-12 < |x|)) ∧
    (f.over = true → (f.lon_wrap = none → k = 0) ∧
      ∀ w, f.lon_wrap = some w → |x' + s - w| < π + 1.0e-12 ∧ 2 * π * |(k : ℝ)| < |x + s - w| + π + 1.0e-12 ∧
        (k = 0 ↔ |x + s - w| < π + 1.0e-12))

/-- Without `+over`: the longitude comes back itself; or it lies within `1e-12` rad of the edge of the turn and the other name of the same
meridian comes back, one turn away and within `1e-12` rad of the other edge; or it was beyond the turn. -/
theorem z3_name_cases (f : Frame ℝ) (s x x' : ℝ) (ho : f.over = false) (h : Z3Name f s x x') :
    (x' = x ∧ |x| < π + 1.0e-12) ∨
      (π - 1.0e-12 < |x| ∧ |x| < π + 1.0e-12 ∧ π - 1.0e-12 < |x'| ∧ |x'| < π + 1.0e-12 ∧
        (x' = x - 2 * π ∧ 0 < x ∨ x' = x + 2 * π ∧ x < 0)) ∨
      (π + 1.0e-12 ≤ |x| ∧ |x'| < π + 1.0e-12 ∧ ∃ k : ℤ, x' = x + 2 * π * k ∧ 1 ≤ |k| ∧ |k| ≤ 2) := by
  obtain ⟨k, rfl, h1, -⟩ := h
  obtain ⟨r, k2, far⟩ := h1 ho
  have hp := pi_gt_three
  by_cases k0 : k = 0
  · subst k0
    left
    simpa using r
  right
  rcases lt_or_ge |x| (π + 1.0e-12) with near | out
  · left
    have b := z3_turns_bound 0 x k (by simpa using r)
    rw [sub_zero] at b
    have k1 : |(k : ℝ)| < 2 := by norm_num at near b ⊢; nlinarith [abs_nonneg (k : ℝ)]
    have k1 : |k| < 2 := by exact_mod_cast k1
    have back : π - 1.0e-12 < |x + 2 * π * k| := by
      have := z3_turned 0 (x + 2 * π * k) (-k) (by push_cast; rw [show x + 2 * π * k + 2 * π * -(k : ℝ) - 0 = x by ring]; exact near)
        (by simpa using k0)
      simpa using this
    refine ⟨far k0, near, back, r, ?_⟩
    rw [abs_lt] at r near
    norm_num at r near
    rcases abs_lt.mp k1 with ⟨a, b⟩
    have : k = 1 ∨ k = -1 := by omega
    rcases this with rfl | rfl
    · right; exact ⟨by push_cast; ring, by push_cast at r; linarith [r.2]⟩
    · left; exact ⟨by push_cast; ring, by push_cast at r; linarith [r.1]⟩
  · right
    exact ⟨out, r, k, rfl, Int.one_le_abs k0, k2⟩

/-- So two places are never mistaken: off the last `1e-12` rad before the edge of its turn, a longitude of the turn comes back itself. -/
theorem z3_name_exact (f : Frame ℝ) (s x x' : ℝ) (h : Z3Name f s x x') (ht : Z2WrapInTurn f s x) : x' = x := by
  obtain ⟨k, rfl, h1, h2⟩ := h
  have k0 : k = 0 := by
    unfold Z2WrapInTurn at ht
    cases ho : f.over
    · rw [ho] at ht
      by_contra k0
      exact absurd ((h1 ho).2.2 k0) (not_lt.mpr (by simpa using ht.le))
    · rw [if_pos ho] at ht
      obtain ⟨n, m⟩ := h2 ho
      cases hw : f.lon_wrap with
      | none => exact n hw
      | some w => exact ((m w hw).2.2).mpr (by have := ht w hw; norm_num at this ⊢; linarith)
  simp [k0]

/-- `d` is what comes back for `c`: `Z2WrapBack` with the longitude told for every longitude. -/
structure Z3Back (f : Frame ℝ) (s : ℝ) (c d : Coord ℝ) : Prop where
  name : Z3Name f s c.x d.x
  lat : ∃ t, latitude_gate c.y = .ok t ∧ d.y = z2_wrap_lat_out f (z2_wrap_lat_in f t)
  height : d.z = c.z
  time : d.t = c.t

/-- It is at least `Z2WrapBack`, so what follows from that one follows from this one. -/
theorem z3_back_weaker (f : Frame ℝ) (s : ℝ) (c d : Coord ℝ) (b : Z3Back f s c d) : Z2WrapBack f s c d := by
  refine ⟨?_, ?_, z3_name_exact f s c.x d.x b.name, b.lat, b.height, b.time⟩
  · obtain ⟨k, h, -⟩ := b.name; exact ⟨k, h⟩
  · intro ho; obtain ⟨k, -, h, -⟩ := b.name; exact (h ho).1

/-- The latitude that comes back for every point between the poles: the same one without `+geoc`, near enough with it. -/
theorem z3_back_latitude (f : Frame ℝ) (s : ℝ) (c d : Coord ℝ) (b : Z3Back f s c d) (h0 : 0 < f.factor_one_es) (h1 : f.factor_one_es ≤ 1)
    (hy : |c.y| ≤ π / 2) : (f.geoc = false → d.y = c.y) ∧ |d.y - c.y| ≤ 1e-9 * ((1 + 1e-9) / f.factor_one_es - 1) := by
  refine ⟨fun g => (z2_wrap_latitude f s c d (z3_back_weaker f s c d b) h0 h1).2 hy (Or.inl g), ?_⟩
  obtain ⟨t, ht, e⟩ := b.lat
  rw [latitude_gate_ok c.y hy] at ht
  cases ht
  have z := (z2_wrap_geocentric_there c.y f.factor_one_es h0 h1).1
  unfold z2_wrap_lat_out z2_wrap_lat_in at e
  rw [e]
  by_cases g : f.geoc = true
  · simp only [g, if_true]; exact z
  · simp only [g, if_false, Bool.false_eq_true, sub_self, abs_zero]
    exact (abs_nonneg _).trans z

/-- In and out of a frame, for every longitude it accepts, moved in between by the turns of the wrap. -/
theorem z3_frame_back (f : Frame ℝ) (c : Coord ℝ) (off lam phi : ℝ) (m : ℤ) (hr : f.prepare = .Run)
    (ok : prepare_forward f c.x c.y = .ok (lam, phi)) (m0 : f.lon_wrap = none → m = 0)
    (mw : ∀ w, f.lon_wrap = some w → |off + lam + 2 * π * m - w| < π + 1.0e-12 ∧ (m = 0 ↔ |off + lam - w| < π + 1.0e-12)) :
    Z3Back f (off - f.from_greenwich - f.lam0) c
      ⟨(finish_angular f (lam + 2 * π * m) phi).1, (finish_angular f (lam + 2 * π * m) phi).2, c.z, c.t⟩ := by
  obtain ⟨x10, ⟨k, hk, k0⟩, -, t, ht, hp⟩ := z2_wrap_enter f c.x c.y lam phi hr ok
  obtain ⟨j, hj, j1, j2⟩ := z2_wrap_leave f c.x phi (k + m)
  rw [show lam + 2 * π * m = c.x - f.from_greenwich - f.lam0 + 2 * π * ((k + m : ℤ) : ℝ) by rw [hk]; push_cast; ring, hj]
  refine ⟨⟨j, rfl, fun ho => ⟨j2 ho, ?_, fun h => ?_⟩, fun ho => ⟨fun hw => ?_, fun w hw => ?_⟩⟩, ⟨t, ht, by rw [hp]⟩, rfl, rfl⟩
  · have b := z3_turns_bound 0 c.x j (by simpa using j2 ho)
    rw [sub_zero] at b
    have hp := pi_gt_d4
    have : |(j : ℝ)| < 3 := by norm_num at b hp ⊢; nlinarith [abs_nonneg (j : ℝ), pi_lt_d4]
    have : |j| < 3 := by exact_mod_cast this
    omega
  · simpa using z3_turned 0 c.x j (by simpa using j2 ho) h
  · rw [j1 ho, k0 ho, m0 hw]; rfl
  · have jm : j = m := by rw [j1 ho, k0 ho, zero_add]
    have l : ∀ v : ℝ, off + lam + v = c.x + v + (off - f.from_greenwich - f.lam0) := by intro v; rw [hk, k0 ho]; push_cast; ring
    obtain ⟨a, b⟩ := mw w hw
    have l0 := l 0
    simp only [add_zero] at l0
    rw [l] at a
    rw [l0] at b
    subst jm
    refine ⟨a, z3_turns_bound w _ j ?_, b⟩
    rwa [show c.x + (off - f.from_greenwich - f.lam0) + 2 * π * j - w = c.x + 2 * π * j + (off - f.from_greenwich - f.lam0) - w by ring]

end ProjModel
