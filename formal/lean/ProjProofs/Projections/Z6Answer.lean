import ProjProofs.Projections.Z6Kernel

/-! # What a step answers on the way back, for every longitude, whatever its kernel answers -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- The longitude that a step gives to its kernel is the one from the central meridian, up to whole turns. -/
theorem z6_lam_turns (f : Frame ℝ) (x : ℝ) : ∃ j : ℤ, z3_lam f x = x - f.from_greenwich - f.lam0 + 2 * π * j := by
  by_cases ho : f.over = true
  · exact ⟨0, by simp [z3_lam, ho]⟩
  · unfold z3_lam
    rw [if_neg ho]
    obtain ⟨a, h1⟩ := angle.adjlon_congr ((if π < |x| then angle.adjlon x else x) - f.from_greenwich - f.lam0)
    obtain ⟨b, h2⟩ := angle.adjlon_congr x
    by_cases p : π < |x|
    · rw [if_pos p] at h1 ⊢; exact ⟨-a - b, by rw [h1, h2]; push_cast; ring⟩
    · rw [if_neg p] at h1 ⊢; exact ⟨-a, by rw [h1]; push_cast; ring⟩

/-- When a step draws a point and then answers a place for it, its kernel did both: the latitude, the height and the time answered are those of the
kernel, and the longitude is, up to `k` whole turns, as far from the one received as what the kernel answers is from what it received. With `+over`,
`k = 0`; without it, what comes back is in the turn around 0. Nothing is asked of `+lon_wrap`. -/
theorem z6_answer (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1)
    (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Kernel ℝ) (c d e : Coord ℝ) (hy : |c.y| ≤ π / 2)
    (ok : (classic_step f K).forward c = .ok d) (back : (classic_step f K).inverse d = .ok e) :
    ∃ (x y lam' : ℝ) (k : ℤ), K.forward (z3_lam f c.x) c.y = .ok (x, y) ∧ K.inverse x y = .ok (lam', e.y) ∧ e.z = c.z ∧ e.t = c.t ∧
      e.x - (c.x + 2 * π * k) = lam' - z3_lam f c.x ∧ (f.over = true → k = 0) ∧ (f.over = false → |e.x| < π + 1.0e-12) := by
  have dr := z4_drawn f ha hu hr hg K c d hy ok
  cases hI : K.inverse ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra) with
  | error err =>
    exfalso
    have : Classic.inverse ⟨f, K, none⟩ d = .ok e := back
    unfold Classic.inverse at this
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.ra',
      hI, bind, Except.bind] at this
    cases this
  | ok p =>
    obtain ⟨lam', phi'⟩ := p
    obtain ⟨x', k, h1, h2, h3, h4⟩ := z6_back f ha hu hv hr hg K c d hy ok lam' phi' (by
      intro x y h
      rw [dr] at h
      cases h
      exact hI)
    rw [back] at h1
    cases h1
    exact ⟨_, _, lam', k, dr, hI, rfl, rfl, h2, h3, h4⟩

end ProjModel
