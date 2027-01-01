import ProjProofs.Projections.Z3Kernel

/-! # Round trips of a step whose kernel gives the latitude back within a bound, for every longitude -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- What a step answers is what its kernel answers, once the units and the false origin are taken off. -/
theorem z4_drawn (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hu : f.fr_meter * f.to_meter = 1) (hr : f.prepare = .Run)
    (hg : f.geoc = false) (K : Kernel ℝ) (c d : Coord ℝ) (hy : |c.y| ≤ π / 2) (ok : (classic_step f K).forward c = .ok d) :
    K.forward (z3_lam f c.x) c.y = .ok ((f.to_meter * d.x - f.x0) * f.earth.ra, (f.to_meter * d.y - f.y0) * f.earth.ra) := by
  have hp := z3_entered hr hg hy ok
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have ok2 : Classic.forward ⟨f, K, none⟩ c = .ok d := ok
  unfold Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : K.forward (z3_lam f c.x) c.y with
  | error err => rw [hF] at ok2; cases ok2
  | ok p =>
    rw [hF] at ok2
    cases ok2
    have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
      intro w off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    exact congrArg Except.ok (Prod.ext (cancel p.1 f.x0).symm (cancel p.2 f.y0).symm)

/-- A kernel that gives back the longitude that it received, and a latitude of which `P` holds. -/
theorem z4_within (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hu : f.fr_meter * f.to_meter = 1)
    (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Kernel ℝ) (c d : Coord ℝ) (P : ℝ → Prop)
    (hy : |c.y| ≤ π / 2) (ok : (classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (z3_lam f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → ∃ phi', K.inverse x y = .ok (z3_lam f c.x, phi') ∧ P phi') :
    ∃ phi', Z3Comes (classic_step f K) f c d phi' ∧ P phi' := by
  obtain ⟨phi', hI, hP⟩ := hk _ _ (z4_drawn f ha hu hr hg K c d hy ok) rfl rfl
  refine ⟨phi', z3_classic_frame f ha hu hv hr hg K c d phi' hy ok fun x y _ ex ey => ?_, hP⟩
  rw [ex, ey]; exact hI

/-- A kernel whose forward sees the longitude only up to whole turns, and which gives back a longitude of `(-π, π]`: the edge of the turn
needs no condition. With `+over` the longitude must be within half a turn of the central meridian. -/
theorem z4_turns (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hu : f.fr_meter * f.to_meter = 1)
    (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Kernel ℝ) (c d : Coord ℝ) (P : ℝ → Prop)
    (hy : |c.y| ≤ π / 2) (hl : f.over = true → -π < c.x - f.from_greenwich - f.lam0 ∧ c.x - f.from_greenwich - f.lam0 ≤ π)
    (turn : ∀ l : ℝ, ∀ i : ℤ, K.forward (l + i * (2 * π)) c.y = K.forward l c.y) (ok : (classic_step f K).forward c = .ok d)
    (hk : ∀ l x y, (∃ i : ℤ, l = z3_lam f c.x + i * (2 * π)) → -π < l → l ≤ π → K.forward l c.y = .ok (x, y) →
      x = (f.to_meter * d.x - f.x0) * f.earth.ra → y = (f.to_meter * d.y - f.y0) * f.earth.ra →
      ∃ phi', K.inverse x y = .ok (l, phi') ∧ P phi') :
    ∃ phi', Z3Comes (classic_step f K) f c d phi' ∧ P phi' := by
  obtain ⟨i, i1, i2⟩ : ∃ i : ℤ, (-π < z3_lam f c.x + 2 * π * i ∧ z3_lam f c.x + 2 * π * i ≤ π) ∧ (f.over = true → i = 0) := by
    by_cases ho : f.over = true
    · have : z3_lam f c.x = c.x - f.from_greenwich - f.lam0 := by simp [z3_lam, ho]
      exact ⟨0, by rw [this]; simpa using hl ho, fun _ => rfl⟩
    · obtain ⟨i, a, b⟩ := z2_wrap_name (z3_lam f c.x)
      exact ⟨i, ⟨a, b⟩, fun h => absurd h ho⟩
  have r : z3_lam f c.x + 2 * π * i = z3_lam f c.x + i * (2 * π) := by ring
  rw [r] at i1
  obtain ⟨phi', hI, hP⟩ := hk _ _ _ ⟨i, rfl⟩ i1.1 i1.2 (by rw [turn]; exact z4_drawn f ha hu hr hg K c d hy ok) rfl rfl
  refine ⟨phi', z3_projection f K ha hu hv hr hg c d phi' hy ok fun lam X Y hp hF ex ey => ⟨i, ?_, i2⟩, hP⟩
  rw [z3_lam_prepare f _ _ _ _ hr hp, r, ex, ey]
  exact hI

end ProjModel
