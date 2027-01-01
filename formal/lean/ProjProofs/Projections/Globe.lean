import ProjProofs.Reals
import ProjModel.Gen.projections.globe.s01

/-! # `on_globe`: the inverse of a projection gives a latitude, or refuses -/

namespace ProjModel.Gen.projections.globe

open Real

private theorem rounding : (ROUNDING : ℝ) = 1e-9 := by unfold ROUNDING; norm_num

/-- The latitude nearest to `phi`: `phi` itself between the poles, else the pole. -/
noncomputable def cap (phi : ℝ) : ℝ := Rs.clampF phi (-(π / 2)) (π / 2)

theorem cap_cases (phi : ℝ) : (|phi| ≤ π / 2 ∧ cap phi = phi) ∨ cap phi = -(π / 2) ∨ cap phi = π / 2 := by
  unfold cap Rs.clampF
  split_ifs with h1 h2
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inl ⟨abs_le.mpr ⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩

theorem cap_eq {phi : ℝ} (h : |phi| ≤ π / 2) : cap phi = phi := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold cap Rs.clampF
  rw [ite_eq_right (not_lt.mpr h1), ite_eq_right (not_lt.mpr h2)]

theorem cap_le (phi : ℝ) : |cap phi| ≤ π / 2 := by
  have hp := pi_pos
  rcases cap_cases phi with ⟨h, e⟩ | e | e <;> rw [e]
  · exact h
  · rw [abs_neg, abs_of_pos (by linarith)]
  · rw [abs_of_pos (by linarith)]

/-- Inside the poles, it is the latitude itself. -/
theorem cap_inside {phi : ℝ} (h : |cap phi| < π / 2) : cap phi = phi := by
  have hp := pi_pos
  rcases cap_cases phi with ⟨-, e⟩ | e | e
  · exact e
  · rw [e, abs_neg, abs_of_pos (by linarith)] at h; exact absurd h (lt_irrefl _)
  · rw [e, abs_of_pos (by linarith)] at h; exact absurd h (lt_irrefl _)

/-- It is as near to any latitude as `phi` is, or nearer. -/
theorem cap_near (phi : ℝ) {t : ℝ} (ht : |t| ≤ π / 2) : |cap phi - t| ≤ |phi - t| := by
  obtain ⟨t1, t2⟩ := abs_le.mp ht
  unfold cap Rs.clampF
  split_ifs
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · exact le_rfl

/-- What `on_globe` is: the nearest latitude when the one found is `1e-9` rad beyond a pole at most, else a refusal. -/
theorem on_globe_eq (lam phi : ℝ) :
    on_globe lam phi = if π / 2 + 1e-9 < |phi| then .error .OutsideDomain else .ok (lam, cap phi) := by
  unfold on_globe cap
  simp only [num_abs, fracPi2_real, rounding, gt_iff_lt]
  split <;> rfl

theorem on_globe_cap {lam phi : ℝ} (h : |phi| ≤ π / 2 + 1e-9) : on_globe lam phi = .ok (lam, cap phi) := by
  rw [on_globe_eq, ite_eq_right (not_lt.mpr h)]

/-- A place on the globe is given as it is. -/
theorem on_globe_ok {l p lam phi : ℝ} (h : |phi| ≤ π / 2) (hl : l = lam) (hp : p = phi) : on_globe l p = .ok (lam, phi) := by
  rw [hl, hp, on_globe_cap (h.trans (le_add_of_nonneg_right (by norm_num))), cap_eq h]

/-- What is given: the longitude found, and the latitude nearest to the one found, which is `1e-9` rad beyond a pole at most. -/
theorem on_globe_sound {lam phi l p : ℝ} (ok : on_globe lam phi = .ok (l, p)) :
    lam = l ∧ cap phi = p ∧ |phi| ≤ π / 2 + 1e-9 := by
  rw [on_globe_eq] at ok
  split at ok
  · cases ok
  · next h => cases ok; exact ⟨rfl, rfl, not_lt.mp h⟩

/-- **No inverse that ends here gives a latitude beyond a pole.** -/
theorem on_globe_latitude {lam phi l p : ℝ} (ok : on_globe lam phi = .ok (l, p)) : |p| ≤ π / 2 := by
  rw [← (on_globe_sound ok).2.1]; exact cap_le phi

/-- The point is refused when the latitude found is more than `1e-9` rad beyond a pole, and only then. -/
theorem on_globe_refuses (lam phi : ℝ) : (∃ e, on_globe lam phi = .error e) ↔ π / 2 + 1e-9 < |phi| := by
  rw [on_globe_eq]
  split
  · next h => exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · next h => exact ⟨fun ⟨_, e⟩ => (by cases e), fun k => absurd k h⟩

theorem on_globe_neg (lam phi : ℝ) : on_globe (-lam) phi = (on_globe lam phi).map fun p => (-p.1, p.2) := by
  rw [on_globe_eq, on_globe_eq]; split <;> rfl

end ProjModel.Gen.projections.globe
