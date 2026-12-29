import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.deformation.s13

/-! # `deformation`: the unit of a horizontal grid, the grid index -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.all false

namespace ProjModel.Gen.projections.models.deformation

open LotC ProjModel.Gen.engine

/-- The factor of a horizontal grid follows the unit of its east band: arc-seconds (also written
`arc-seconds per year`) and degrees become radians, anything else, millimetres included, stays as it is. -/
theorem horizontal_layout_factor (grid : Gen.projections.models.grid.Grid ℝ) :
    let l := horizontal_layout grid
    let u := Gen.projections.models.grid.Grid.unit' grid l.1
    (u = "arc-second" ∨ u = "arc-seconds per year" → l.2.2 = Real.pi / 648000) ∧
    (u = "degree" → l.2.2 = Real.pi / 180) ∧
    (u ≠ "arc-second" → u ≠ "arc-seconds per year" → u ≠ "degree" → l.2.2 = 1) := by
  intro l u
  have key : l.2.2 = (match u with
      | "arc-second" | "arc-seconds per year" => Real.pi / 180 / 3600
      | "degree" => Real.pi / 180
      | _ => 1) := by
    simp only [l, u, horizontal_layout, id_run, num_pi, num_div, num_ofScientific]
    norm_num
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h) <;> rw [key, h] <;> simp <;> ring
  · intro h; rw [key, h]; simp
  · intro h1 h2 h3
    rw [key]
    clear key
    clear_value u
    split
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · rfl

/-- A grid index is refused exactly when negative (or beyond `u64`), and kept otherwise. -/
theorem index_ok (i j : Int) : index (α := ℝ) i = .ok j ↔ j = i ∧ 0 ≤ i ∧ i ≤ 2 ^ 64 - 1 := by
  unfold index
  split_ifs with h
  · simp only [Except.mapError, Except.ok.injEq]
    exact ⟨fun e => ⟨e.symm, h⟩, fun e => e.1.symm⟩
  · simp only [Except.mapError, reduceCtorEq, false_iff]
    rintro ⟨-, h1, h2⟩
    exact h ⟨h1, h2⟩

end ProjModel.Gen.projections.models.deformation
