import ProjProofs.Reals
import ProjModel.Gen.iso19111.pipeline.s01

/-! # Small state changes of the PROJ string formatter -/

namespace ProjModel.TxFormatter

open ProjModel Gen.iso19111.pipeline

variable {α : Type} [Num α]

theorem depth_back (d : ℤ) (h0 : 0 ≤ d) (h1 : d < 2 ^ 64) : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (d + 1 - 1)) = d := by
  unfold Rs.imax Rs.imin; omega

/-- The omission of the Z unit is counted: after a push it is on, and the pop gives the formatter back as it was, a
nested omission included. -/
theorem tx_omit_z_push_pop (f : PipelineFormatter) (h0 : 0 ≤ f.omit_z_unit_depth) (h1 : f.omit_z_unit_depth < 2 ^ 64) :
    PipelineFormatter.omits_z_unit_conversion (α := α) (PipelineFormatter.push_omit_z_unit_conversion (α := α) f) = true
      ∧ PipelineFormatter.pop_omit_z_unit_conversion (α := α) (PipelineFormatter.push_omit_z_unit_conversion (α := α) f) = f := by
  constructor
  · exact decide_eq_true (by change f.omit_z_unit_depth + 1 > 0; omega)
  · change ({ f with omit_z_unit_depth := _ } : PipelineFormatter) = f
    change ({ f with omit_z_unit_depth := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (f.omit_z_unit_depth + 1 - 1)) } : PipelineFormatter) = f
    rw [depth_back _ h0 h1]

/-- The same for the horizontal CRS inside a vertical transformation. -/
theorem tx_omit_horizontal_push_pop (f : PipelineFormatter) (h0 : 0 ≤ f.omit_horizontal_depth)
    (h1 : f.omit_horizontal_depth < 2 ^ 64) :
    PipelineFormatter.omits_horizontal_in_vertical (α := α)
        (PipelineFormatter.push_omit_horizontal_in_vertical (α := α) f) = true
      ∧ PipelineFormatter.pop_omit_horizontal_in_vertical (α := α)
        (PipelineFormatter.push_omit_horizontal_in_vertical (α := α) f) = f := by
  constructor
  · exact decide_eq_true (by change f.omit_horizontal_depth + 1 > 0; omega)
  · change ({ f with omit_horizontal_depth := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (f.omit_horizontal_depth + 1 - 1)) } : PipelineFormatter) = f
    rw [depth_back _ h0 h1]

/-- One pop too many changes nothing: neither count goes below zero. -/
theorem tx_omit_pop_empty (f : PipelineFormatter) :
    (f.omit_z_unit_depth = 0 → PipelineFormatter.pop_omit_z_unit_conversion (α := α) f = f)
      ∧ (f.omit_horizontal_depth = 0 → PipelineFormatter.pop_omit_horizontal_in_vertical (α := α) f = f) := by
  obtain ⟨a, b, c, d, e, g, z, h, t⟩ := f
  constructor
  · intro e; change z = 0 at e; subst e; rfl
  · intro e; change h = 0 at e; subst e; rfl

theorem set_last {β : Type} [Inhabited β] (l : Array β) (x y : β) :
    (0 ≤ Int.ofNat (l.push x).size - 1 ∧ Int.ofNat (l.push x).size - 1 < Int.ofNat (l.push x).size)
      ∧ Rs.idx (l.push x) (Int.ofNat (l.push x).size - 1) = x
      ∧ Rs.setIdx (l.push x) (Int.ofNat (l.push x).size - 1) y = l.push y := by
  have e : (Int.ofNat (l.push x).size - 1).toNat = l.size := by simp
  refine ⟨by simp, ?_, ?_⟩
  · unfold Rs.idx; rw [e]; simp
  · unfold Rs.setIdx; rw [e]; apply Array.ext' ; simp

/-- `invert_last_step` marks the last step as inverted and touches no other. -/
theorem tx_invert_last_step (f : PipelineFormatter) (before : Array Step) (s : Step) (h : f.steps = before.push s) :
    PipelineFormatter.invert_last_step (α := α) f = { f with steps := before.push { s with inverted := true } } := by
  obtain ⟨a, b, c, d, e, g, z, i, t⟩ := f
  change a = _ at h
  subst h
  obtain ⟨h1, h2, h3⟩ := set_last before s { s with inverted := true }
  unfold PipelineFormatter.invert_last_step
  dsimp only
  rw [ite_eq_left h1, h2, h3]
  rfl

/-- It sets the mark, it does not flip it: asked twice, the step stays inverted. -/
theorem tx_invert_last_step_twice (f : PipelineFormatter) :
    PipelineFormatter.invert_last_step (α := α) (PipelineFormatter.invert_last_step (α := α) f)
      = PipelineFormatter.invert_last_step (α := α) f := by
  obtain ⟨a, b, c, d, e, g, z, i, t⟩ := f
  by_cases h : a = #[]
  · subst h; rfl
  · obtain ⟨l, x, rfl⟩ : ∃ l x, a = l.push x :=
      ⟨a.pop, a.back!, Array.eq_push_pop_back!_of_size_ne_zero (by simpa using h)⟩
    rw [tx_invert_last_step ⟨l.push x, b, c, d, e, g, z, i, t⟩ l x rfl]
    exact tx_invert_last_step _ l { x with inverted := true } rfl

/-- `add_number` puts one parameter at the end of the last step, its value written by `proj_number`, and touches
nothing else. -/
theorem tx_add_number (f : PipelineFormatter) (before : Array Step) (s : Step) (h : f.steps = before.push s)
    (key : String) (value : α) :
    PipelineFormatter.add_number (α := α) f key value
      = { f with steps := before.push { s with params := s.params.push { key := key, value := proj_number (α := α) value } } } := by
  obtain ⟨a, b, c, d, e, g, z, i, t⟩ := f
  change a = _ at h
  subst h
  obtain ⟨h1, h2, h3⟩ := set_last before s { s with params := s.params.push { key := key, value := proj_number (α := α) value } }
  unfold PipelineFormatter.add_number PipelineFormatter.push_param
  have he : ¬ ((before.push s).isEmpty = true) := by simp
  simp only [he, Bool.false_eq_true, ite_false]
  rw [ite_eq_left h1, h2, h3]
  rfl

end ProjModel.TxFormatter
