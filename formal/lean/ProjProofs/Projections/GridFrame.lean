import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift`: the frame of a grid and the shift of a cell -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The offsets from the south-west corner differ from the point by at most one turn of longitude, and by none when
the longitude is already over the grid (within its epsilon). -/
theorem h_normalize_spec (e : Extent ℝ) (lon lat : ℝ) :
    (h_normalize e lon lat).2 = lat - e.south ∧
    (∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ (h_normalize e lon lat).1 = lon - e.west + 2 * Real.pi * k) ∧
    (0 ≤ lon - e.west + e.epsilon → lon - e.west - e.epsilon ≤ e.east - e.west → (h_normalize e lon lat).1 = lon - e.west) := by
  unfold h_normalize
  simp only [num_add, num_sub, num_lt, num_gt, zero_lit, tau_real, id_run, id_pure]
  split_ifs with a b
  · exact ⟨rfl, ⟨1, by norm_num, le_refl _, by push_cast; simp⟩, fun h _ => absurd a (not_lt.mpr h)⟩
  · exact ⟨rfl, ⟨-1, le_refl _, by norm_num, by push_cast; simp; ring⟩, fun _ h => absurd b (not_lt.mpr h)⟩
  · exact ⟨rfl, ⟨0, by norm_num, by norm_num, by simp⟩, fun _ _ => rfl⟩

/-- A projected grid takes the point as it is; a geographic one moves the longitude by at most one turn and leaves
a longitude within the extent alone. The latitude never changes. -/
theorem normalize_xy_spec (e : Extent ℝ) (x y : ℝ) :
    (normalize_xy e x y).2 = y ∧
    (∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ (e.geographic = false → k = 0) ∧ (normalize_xy e x y).1 = x + 2 * Real.pi * k) ∧
    (e.west - e.epsilon ≤ x → x ≤ e.east + e.epsilon → (normalize_xy e x y).1 = x) := by
  unfold normalize_xy
  simp only [num_add, num_sub, num_lt, num_gt, tau_real, id_run, id_pure]
  split_ifs with g a b
  · exact ⟨rfl, ⟨1, by norm_num, le_refl _, fun h => absurd h (by simp [g]), by push_cast; simp⟩, fun h _ => absurd a (not_lt.mpr h)⟩
  · exact ⟨rfl, ⟨-1, le_refl _, by norm_num, fun h => absurd h (by simp [g]), by push_cast; simp; ring⟩, fun _ h => absurd b (not_lt.mpr h)⟩
  · exact ⟨rfl, ⟨0, by norm_num, by norm_num, fun _ => rfl, by simp⟩, fun _ _ => rfl⟩
  · exact ⟨rfl, ⟨0, by norm_num, by norm_num, fun _ => rfl, by simp⟩, fun _ _ => rfl⟩

/-- Horizontal offsets of a geographic grid are read in arc-seconds and returned in radians; offsets in metres, and
a lone band, are returned as they are. The height is never scaled. -/
theorem finish_shift_units (s : Shift ℝ) (plan : Plan) :
    (finish_shift s plan).z = s.z ∧
    (plan.x.isSome = true → plan.y.isSome = true → plan.easting = false →
      (finish_shift s plan).x = s.x * (Real.pi / 180 / 3600) ∧ (finish_shift s plan).y = s.y * (Real.pi / 180 / 3600)) ∧
    (plan.easting = true ∨ plan.x = none ∨ plan.y = none → finish_shift s plan = s) := by
  unfold finish_shift
  simp only [ARCSEC, num_mul, num_div, num_pi, id_run, id_pure, show (180.0 : ℝ) = 180 by norm_num, show (3600.0 : ℝ) = 3600 by norm_num]
  split_ifs with c
  · refine ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun h => ?_⟩
    obtain ⟨⟨c1, c2⟩, c3⟩ := c
    rcases h with h | h | h
    · exact absurd h c3
    · simp [h] at c1
    · simp [h] at c2
  · exact ⟨rfl, fun a b d => absurd ⟨⟨a, b⟩, by simp [d]⟩ c, fun _ => rfl⟩

/-- A height is the interpolated value, alone or with a horizontal shift, and a missing height gives no shift at all. PROJ
9.9.1 answers a shift of 0 for a height read alone where a node has no data. -/
theorem g_shift_height (plan : Plan) (take : ℤ → Option ℝ) :
    (plan.x = none ∨ plan.y = none → g_shift plan take =
      plan.z.elim (some ⟨0, 0, 0⟩) (fun z => (take z).map (fun h => ⟨0, 0, h⟩))) ∧
    (∀ x y z s, plan.x = some x → plan.y = some y → plan.z = some z → g_shift plan take = some s → take z = some s.z) ∧
    (∀ x y s, plan.x = some x → plan.y = some y → plan.z = none → g_shift plan take = some s → s.z = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold g_shift
    cases hx : plan.x <;> cases hy : plan.y <;> cases hz : plan.z <;> simp [hx, hy, zero_lit] at h ⊢ <;>
      first | rfl | (cases take _ <;> rfl)
  · intro x y z s hx hy hz h
    unfold g_shift at h
    cases h1 : take x <;> cases h2 : take y <;> cases h3 : take z <;> simp [hx, hy, hz, h1, h2, h3] at h
    rw [← h, (finish_shift_units _ plan).1]
  · intro x y s hx hy hz h
    unfold g_shift at h
    cases h1 : take x <;> cases h2 : take y <;> simp [hx, hy, hz, h1, h2, zero_lit] at h
    rw [← h, (finish_shift_units _ plan).1]

end ProjModel.Gen.projections.gridshift
