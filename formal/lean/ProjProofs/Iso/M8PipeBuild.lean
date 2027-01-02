import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01

/-! # The formatter of PROJ strings: grid names, flags, sums -/

namespace ProjModel.M8PipeBuild

open ProjModel Gen.iso19111 Gen.iso19111.pipeline

variable {α : Type} [Num α]

/-- A grid that the list does not know keeps its name and is not read backwards. -/
theorem m8_grid_unknown (f : PipelineFormatter) (n : String) (h : ∀ g ∈ f.grid_names, g.1 ≠ n) :
    PipelineFormatter.grid_name (α := α) f n = n ∧ PipelineFormatter.grid_is_inverse (α := α) f n = false := by
  constructor
  · unfold PipelineFormatter.grid_name
    have : f.grid_names.find? (fun ((original, _, _) : (String × String × Bool)) => decide (original = n)) = none := by
      rw [Array.find?_eq_none]
      rintro ⟨a, b, c⟩ m
      simpa using h _ m
    rw [this]; rfl
  · unfold PipelineFormatter.grid_is_inverse
    rw [Array.any_eq_false]
    intro i hi
    have := h _ (Array.getElem_mem hi)
    revert this
    generalize f.grid_names[i] = g
    obtain ⟨a, b, c⟩ := g
    intro k
    simp at k; simp [k]

/-- With one entry for the grid, the PROJ name and the direction are those of the entry. -/
theorem m8_grid_known (n p : String) (i : Bool) :
    PipelineFormatter.grid_name (α := α) (PipelineFormatter.with_grid_names (α := α) #[(n, p, i)]) n = p
      ∧ PipelineFormatter.grid_is_inverse (α := α) (PipelineFormatter.with_grid_names (α := α) #[(n, p, i)]) n = i := by
  constructor
  · simp [PipelineFormatter.grid_name, PipelineFormatter.with_grid_names]
  · simp [PipelineFormatter.grid_is_inverse, PipelineFormatter.with_grid_names]

/-- The settings change one field each, and leave the steps already written alone. -/
theorem m8_settings (f : PipelineFormatter) (t : TmercExport) :
    PipelineFormatter.set_optimize_units (α := α) f = { f with optimize_units := true }
      ∧ PipelineFormatter.with_grid_steps (α := α) f = { f with grid_steps := true }
      ∧ PipelineFormatter.with_tmerc (α := α) f t = { f with tmerc := t }
      ∧ (PipelineFormatter.with_grid_names (α := α) f.grid_names).steps = #[] := ⟨rfl, rfl, rfl, rfl⟩

/-- `finish` is `finish_layout` on one line, or on lines of 80 characters with an indentation of 2. -/
theorem m8_finish (f : PipelineFormatter) :
    PipelineFormatter.finish (α := α) f .Single = PipelineFormatter.finish_layout (α := α) f .Single
      ∧ PipelineFormatter.finish (α := α) f .Multi = PipelineFormatter.finish_layout (α := α) f (.Multi 2 80) := ⟨rfl, rfl⟩

/-! ## The sum of two geocentric translations -/

theorem helmert_eq (p c : Step) :
    helmert_sum (α := ℝ) p c = (do
      let a ← value_of (α := ℝ) p "x"; let b ← value_of (α := ℝ) c "x"
      let d ← value_of (α := ℝ) p "y"; let e ← value_of (α := ℝ) c "y"
      let f ← value_of (α := ℝ) p "z"; let g ← value_of (α := ℝ) c "z"
      some #[(if p.inverted = true then (-1.0 : ℝ) else 1.0) * a + (if c.inverted = true then (-1.0 : ℝ) else 1.0) * b,
        (if p.inverted = true then (-1.0 : ℝ) else 1.0) * d + (if c.inverted = true then (-1.0 : ℝ) else 1.0) * e,
        (if p.inverted = true then (-1.0 : ℝ) else 1.0) * f + (if c.inverted = true then (-1.0 : ℝ) else 1.0) * g]) := by
  unfold helmert_sum
  simp only [List.mapIdx_toArray, List.mapIdx_cons, List.mapIdx_nil, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  cases value_of (α := ℝ) p "x" <;> cases value_of (α := ℝ) c "x" <;> cases value_of (α := ℝ) p "y" <;>
    cases value_of (α := ℝ) c "y" <;> cases value_of (α := ℝ) p "z" <;> cases value_of (α := ℝ) c "z" <;>
    simp [Rs.setIdx] <;> rfl

/-- A translation followed by its own inverse sums to zero. -/
theorem m8_helmert_sum_inverse (p : Step) (x y z : ℝ) (hx : value_of (α := ℝ) p "x" = some x) (hy : value_of (α := ℝ) p "y" = some y)
    (hz : value_of (α := ℝ) p "z" = some z) :
    helmert_sum (α := ℝ) p { p with inverted := !p.inverted } = some #[0, 0, 0] := by
  have v (k : String) : value_of (α := ℝ) { p with inverted := !p.inverted } k = value_of (α := ℝ) p k := rfl
  rw [helmert_eq, v, v, v, hx, hy, hz]
  cases p.inverted <;> simp <;> norm_num

/-- The order of the two translations does not change the sum. -/
theorem m8_helmert_sum_comm (p c : Step) : helmert_sum (α := ℝ) p c = helmert_sum (α := ℝ) c p := by
  rw [helmert_eq, helmert_eq]
  cases value_of (α := ℝ) p "x" <;> cases value_of (α := ℝ) c "x" <;> cases value_of (α := ℝ) p "y" <;>
    cases value_of (α := ℝ) c "y" <;> cases value_of (α := ℝ) p "z" <;> cases value_of (α := ℝ) c "z" <;>
    simp [add_comm]

end ProjModel.M8PipeBuild
