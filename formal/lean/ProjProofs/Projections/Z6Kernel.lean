import ProjProofs.Projections.Z4Kernel

/-! # There and back through a step whose kernel gives the longitude and the latitude back within a bound, for every longitude -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- A step in any frame without `+geoc`, whatever `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`: when its kernel answers
`(lam', phi')` for the point drawn, the step answers the latitude `phi'`, the height and the time exactly, and a longitude as far from the one
received, up to `k` whole turns, as `lam'` is from the longitude that the kernel received. With `+over`, `k = 0`; without it, what comes back is
in the turn around 0. -/
theorem z6_back (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1)
    (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Kernel ℝ) (c d : Coord ℝ) (hy : |c.y| ≤ π / 2)
    (ok : (classic_step f K).forward c = .ok d) (lam' phi' : ℝ)
    (hk : ∀ x y, K.forward (z3_lam f c.x) c.y = .ok (x, y) → K.inverse x y = .ok (lam', phi')) :
    ∃ (x' : ℝ) (k : ℤ), (classic_step f K).inverse d = .ok { c with x := x', y := phi' } ∧
      x' - (c.x + 2 * π * k) = lam' - z3_lam f c.x ∧ (f.over = true → k = 0) ∧ (f.over = false → |x'| < π + 1.0e-12) := by
  have dr := z4_drawn f ha hu hr hg K c d hy ok
  have ki := hk _ _ dr
  have hp := z3_entered hr hg hy ok
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hz : f.vto_meter * d.z - f.z0 = c.z ∧ d.t = c.t := by
    have ok2 : Classic.forward ⟨f, K, none⟩ c = .ok d := ok
    unfold Classic.forward at ok2
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, dr, bind, Except.bind, pure, Except.pure] at ok2
    have t := (Except.ok.inj ok2)
    rw [← t]
    exact ⟨by simp only [num_mul, num_add]; rw [← mul_assoc, hv', one_mul, add_sub_cancel_right], rfl⟩
  have inv : (classic_step f K).inverse d = .ok { c with
      x := if f.over = true then lam' + f.from_greenwich + f.lam0 else angle.adjlon (lam' + f.from_greenwich + f.lam0), y := phi' } := by
    show Classic.inverse ⟨f, K, none⟩ d = _
    unfold Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.ra',
      ki, hg, num_add, bind, Except.bind, pure, Except.pure, hz.1, hz.2]
    cases ho : f.over <;> simp [ho]
  by_cases ho : f.over = true
  · refine ⟨_, 0, inv, ?_, fun _ => rfl, fun h => absurd ho (by simp [h])⟩
    have l : z3_lam f c.x = c.x - f.from_greenwich - f.lam0 := by simp [z3_lam, ho]
    rw [if_pos ho, l]; push_cast; ring
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, z3_lam f c.x = c.x - f.from_greenwich - f.lam0 + 2 * π * j := by
      unfold z3_lam
      rw [if_neg ho]
      obtain ⟨a, h1⟩ := angle.adjlon_congr ((if π < |c.x| then angle.adjlon c.x else c.x) - f.from_greenwich - f.lam0)
      obtain ⟨b, h2⟩ := angle.adjlon_congr c.x
      by_cases p : π < |c.x|
      · rw [if_pos p] at h1 ⊢; exact ⟨-a - b, by rw [h1, h2]; push_cast; ring⟩
      · rw [if_neg p] at h1 ⊢; exact ⟨-a, by rw [h1]; push_cast; ring⟩
    obtain ⟨m, hm⟩ := angle.adjlon_congr (lam' + f.from_greenwich + f.lam0)
    refine ⟨_, j - m, inv, ?_, fun h => absurd h ho, fun _ => by rw [if_neg ho]; exact angle.adjlon_range _⟩
    rw [if_neg ho, hm, hj]; push_cast; ring

end ProjModel
