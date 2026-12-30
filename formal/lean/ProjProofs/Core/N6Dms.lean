import ProjProofs.LemmasC
import ProjModel.Gen.engine.s00

/-! # `engine`: the angles read in a text

The parts of an angle written in degrees, minutes and seconds add up. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.N6Dms

open Gen.engine LotC

theorem hemisphere_abs (t : String) (x : ℝ) (h : hemisphere (α := ℝ) t = some x) : |x| = 1 := by
  unfold hemisphere at h
  split at h <;> first | cases h; done | (cases h; norm_num)

/-- Over the reals, an angle in degrees, minutes and seconds: the size of the answer is the size of the degrees read
first, plus the sixtieths and the 3600ths, whatever the hemisphere letter; a text with only a number is this number. -/
theorem n6_assemble_dms (text : String) (v : ℝ) (h : assemble_dms text = some v) :
    ∃ d rest, take_number (Rs.trim text) = some (d, rest) ∧ ((Rs.trimStart rest).isEmpty = true → v = d) ∧
      ∃ m s : ℝ, 0 ≤ m ∧ 0 ≤ s ∧ |v| = |d| + m / 60 + s / 3600 := by
  unfold assemble_dms at h
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, rest⟩, hd, h⟩ := h
  refine ⟨d, rest, hd, ?_⟩
  dsimp only at h
  have a : ∀ x : ℝ, Num.abs x = |x| := fun _ => rfl
  have l1 : (60.0 : ℝ) = 60 := by norm_num
  have l2 : (3600.0 : ℝ) = 3600 := by norm_num
  have e1 : ∀ X hemi : ℝ, |hemi| = 1 → |(|X| * hemi)| = |X| := by intro X hemi hh; rw [abs_mul, abs_abs, hh, mul_one]
  have e2 : ∀ X : ℝ, |X * (if Num.isSignNegative d = true then (-1.0 : ℝ) else 1.0)| = |X| := by
    intro X; rw [abs_mul]; split <;> norm_num
  have p : ∀ x : ℝ, 0 ≤ |x| := abs_nonneg
  by_cases c0 : (Rs.trimStart rest).isEmpty = true
  · rw [if_pos c0] at h
    cases h
    exact ⟨fun _ => rfl, 0, 0, le_refl _, le_refl _, by simp⟩
  · rw [if_neg c0] at h
    refine ⟨fun c => absurd c c0, ?_⟩
    split at h
    · unfold hemisphere_only at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨hemi, h1, h2⟩ := h
      refine ⟨0, 0, le_refl _, le_refl _, ?_⟩
      rw [← h2]; simp only [a, num_mul]; rw [e1 _ _ (hemisphere_abs _ _ h1)]; simp
    simp only [a, num_mul, num_add, num_div, l1, l2] at h
    have g : ∀ m s u : ℝ, 0 ≤ m → 0 ≤ s → |u| = |(|d| + m / 60 + s / 3600)| → ∃ m s : ℝ, 0 ≤ m ∧ 0 ≤ s ∧ |u| = |d| + m / 60 + s / 3600 := by
      intro m s u h1 h2 h3
      exact ⟨m, s, h1, h2, h3.trans (abs_of_nonneg (by have := p d; positivity))⟩
    have g2 : ∀ x y u : ℝ, |u| = |(|d| + |x| / 60 + |y| / 3600)| → ∃ m s : ℝ, 0 ≤ m ∧ 0 ≤ s ∧ |u| = |d| + m / 60 + s / 3600 :=
      fun x y u h => g _ _ u (p x) (p y) h
    have g1 : ∀ x u : ℝ, |u| = |(|d| + |x| / 60)| → ∃ m s : ℝ, 0 ≤ m ∧ 0 ≤ s ∧ |u| = |d| + m / 60 + s / 3600 :=
      fun x u h => g _ 0 u (p x) (le_refl _) (by rw [h]; simp)
    have g0 : ∀ u : ℝ, |u| = |(|d|)| → ∃ m s : ℝ, 0 ≤ m ∧ 0 ≤ s ∧ |u| = |d| + m / 60 + s / 3600 :=
      fun u h => g 0 0 u (le_refl _) (le_refl _) (by rw [h]; simp)
    have k1 : ∀ X hemi : ℝ, |hemi| = 1 → some (|X| * hemi) = some v → |v| = |X| := by
      intro X hemi hh h; injection h with h; rw [← h]; exact e1 _ _ hh
    have k2 : ∀ X : ℝ, some (X * (if Num.isSignNegative d = true then (-1.0 : ℝ) else 1.0)) = some v → |v| = |X| := by
      intro X h; injection h with h; rw [← h]; exact e2 _
    split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · next hh => exact g2 _ _ _ (k1 _ _ (hemisphere_abs _ _ hh) h)
            · split at h
              · cases h
              · exact g2 _ _ _ (k2 _ h)
          · split at h
            · next hh => exact g2 _ _ _ (k1 _ _ (hemisphere_abs _ _ hh) h)
            · split at h
              · cases h
              · exact g2 _ _ _ (k2 _ h)
        · split at h
          · next hh => exact g1 _ _ (k1 _ _ (hemisphere_abs _ _ hh) h)
          · split at h
            · cases h
            · exact g1 _ _ (k2 _ h)
      · split at h
        · split at h
          · split at h
            · next hh => exact g2 _ _ _ (k1 _ _ (hemisphere_abs _ _ hh) h)
            · split at h
              · cases h
              · exact g2 _ _ _ (k2 _ h)
          · split at h
            · next hh => exact g2 _ _ _ (k1 _ _ (hemisphere_abs _ _ hh) h)
            · split at h
              · cases h
              · exact g2 _ _ _ (k2 _ h)
        · split at h
          · next hh => exact g1 _ _ (k1 _ _ (hemisphere_abs _ _ hh) h)
          · split at h
            · cases h
            · exact g1 _ _ (k2 _ h)
    · split at h
      · next hh => exact g0 _ (k1 _ _ (hemisphere_abs _ _ hh) h)
      · split at h
        · cases h
        · exact g0 _ (k2 _ h)

end ProjModel.N6Dms
