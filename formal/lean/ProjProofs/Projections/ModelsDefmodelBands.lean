import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel_grids.s08

/-! # `defmodel_grids`: the bands picked in a grid are bands of the grid -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.defmodel_grids

open LotC
open ProjModel.Gen.projections.gridshift.public'

/-- The east and north bands are bands of the grid, which has at least two. -/
theorem band_pair_in_grid (grid : Grid ℝ) (x y : ℤ) (h : band_pair grid = some (x, y)) :
    2 ≤ Grid.samples_per_pixel grid ∧ 0 ≤ x ∧ x < Grid.samples_per_pixel grid ∧ 0 ≤ y ∧ y < Grid.samples_per_pixel grid := by
  unfold band_pair at h
  generalize hn : Grid.samples_per_pixel grid = n at h ⊢
  simp only [id_bind] at h
  by_cases c : n < 2
  · simp [c, pure] at h
  simp only [c, ite_false] at h
  refine ⟨by omega, ?_⟩
  generalize hs : (Id.run (forIn (Rs.rangeI 0 n) _ _) : ℤ × ℤ × Bool × Bool) = s at h
  have key : 0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2.1 ∧ s.2.1 < n := by
    rw [← hs]
    refine range_inv 0 n (by omega) _ _ (fun (_ : ℤ) (s : ℤ × ℤ × Bool × Bool) => 0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2.1 ∧ s.2.1 < n)
      (fun s : ℤ × ℤ × Bool × Bool => 0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2.1 ∧ s.2.1 < n)
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega) (fun _ h => h) ?_
    rintro k ⟨a, b, f, g⟩ k0 k1 ⟨p1, p2, p3, p4⟩
    refine .inr ?_
    simp only
    split_ifs <;> refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only at * <;> omega
  obtain ⟨a, b, f, g⟩ := s
  simp only [id_run, id_pure] at h key
  split_ifs at h
  all_goals simp only [pure, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    exact key

/-- The vertical band is a band of a grid that has at least one. -/
theorem band_z_in_grid (grid : Grid ℝ) (z : ℤ) (hp : 0 < Grid.samples_per_pixel grid) (h : band_z grid = some z) :
    0 ≤ z ∧ z < Grid.samples_per_pixel grid := by
  unfold band_z at h
  generalize hn : Grid.samples_per_pixel grid = n at h hp ⊢
  simp only [id_bind] at h
  by_cases one : n = 1
  · simp [one, pure] at h
    omega
  simp only [one, ite_false] at h
  by_cases c : n < 3 ∧ Grid.description grid 0 ≠ "vertical_offset"
  · simp [c, pure] at h
  simp only [c, ite_false] at h
  generalize hs : (Id.run (forIn (Rs.rangeI 0 n) _ _) : ℤ × Bool × Bool) = s at h
  -- either the grid has a third band, or its first one is the vertical band and the loop takes a band
  have key : 0 ≤ s.1 ∧ s.1 < n := by
    rw [← hs]
    refine range_inv 0 n (by omega) _ _
      (fun (k : ℤ) (s : ℤ × Bool × Bool) => 0 ≤ s.1 ∧ (3 ≤ n → s.1 < n) ∧
        (n < 3 → (k = 0 ∧ s.1 = 2) ∨ (0 < k ∧ s.1 < n)))
      (fun s : ℤ × Bool × Bool => 0 ≤ s.1 ∧ s.1 < n)
      ⟨by simp only; omega, fun _ => by simp only; omega, fun _ => .inl ⟨rfl, rfl⟩⟩ ?_ ?_
    · rintro ⟨a, f, g⟩ ⟨p1, p2, p3⟩
      refine ⟨p1, ?_⟩
      rcases lt_or_ge n 3 with l | l
      · rcases p3 l with ⟨e, -⟩ | ⟨-, q⟩
        · omega
        · exact q
      · exact p2 l
    · rintro k ⟨a, f, g⟩ k0 k1 ⟨p1, p2, p3⟩
      refine .inr ?_
      have first : n < 3 → k = 0 → Grid.description grid k = "vertical_offset" := by
        intro l e
        subst e
        by_contra d
        exact c ⟨l, d⟩
      simp only at p1 p2 p3 ⊢
      by_cases v : Grid.description grid k = "vertical_offset"
      · split_ifs <;> first
          | contradiction
          | (refine ⟨_, rfl, ?_⟩
             exact ⟨k0, fun _ => k1, fun _ => .inr ⟨by omega, k1⟩⟩)
      · have keep : n < 3 → 0 < k + 1 ∧ a < n := by
          intro l
          rcases p3 l with ⟨e, -⟩ | ⟨-, q⟩
          · exact absurd (first l e) v
          · exact ⟨by omega, q⟩
        split_ifs <;> first
          | contradiction
          | (refine ⟨_, rfl, ?_⟩
             exact ⟨p1, p2, fun l => .inr (keep l)⟩)
  obtain ⟨a, f, g⟩ := s
  simp only [id_run, id_pure] at h key
  split_ifs at h
  all_goals simp only [pure, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst h
    exact key

end ProjModel.Gen.projections.models.defmodel_grids
