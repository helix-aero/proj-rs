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

/-- When the four nodes of the height band hold data the height shift of a cell is their bilinear value; when one
of them has none, or no height band is planned, the shift is `0` and no error is raised (PROJ 9.9.1 answers the same
way). -/
theorem g_bilinear_height (node : Node ℝ) (ix iy : ℤ) (fx fy : ℝ) (plan : Plan) :
    (∀ s v00 v10 v01 v11, plan.z = some s → sample_raw node s ix iy = some v00 → sample_raw node s (ix + 1) iy = some v10 →
      sample_raw node s ix (iy + 1) = some v01 → sample_raw node s (ix + 1) (iy + 1) = some v11 →
      (g_bilinear node ix iy fx fy plan).z = bilinear fx fy v00 v10 v01 v11) ∧
    (∀ s, plan.z = some s → (sample_raw node s ix iy = none ∨ sample_raw node s (ix + 1) iy = none ∨
      sample_raw node s ix (iy + 1) = none ∨ sample_raw node s (ix + 1) (iy + 1) = none) →
      (g_bilinear node ix iy fx fy plan).z = 0) ∧
    (plan.z = none → (g_bilinear node ix iy fx fy plan).z = 0) := by
  have fz : ∀ (s : Shift ℝ), (finish_shift s plan).z = s.z := fun s => (finish_shift_units s plan).1
  have zz : ∃ t : ℤ → Option ℝ, (t = fun sample => (do
      let v00 ← sample_raw node sample ix iy
      let v10 ← sample_raw node sample (ix + 1) iy
      let v01 ← sample_raw node sample ix (iy + 1)
      let v11 ← sample_raw node sample (ix + 1) (iy + 1)
      some (bilinear fx fy v00 v10 v01 v11))) ∧ (g_bilinear node ix iy fx fy plan).z = (plan.z.bind t).getD 0 := by
    refine ⟨_, rfl, ?_⟩
    unfold g_bilinear
    simp only [id_run, id_pure, zero_lit]
    split_ifs <;> exact fz _
  obtain ⟨t, rfl, e⟩ := zz
  refine ⟨?_, ?_, ?_⟩
  · intro s v00 v10 v01 v11 hz h0 h1 h2 h3
    rw [e, hz]
    simp [h0, h1, h2, h3]
  · intro s hz h
    rw [e, hz]
    simp only [Option.bind_some]
    cases h0 : sample_raw node s ix iy with
    | none => rfl
    | some a =>
      cases h1 : sample_raw node s (ix + 1) iy with
      | none => rfl
      | some b =>
        cases h2 : sample_raw node s ix (iy + 1) with
        | none => rfl
        | some c =>
          cases h3 : sample_raw node s (ix + 1) (iy + 1) with
          | none => rfl
          | some d => simp [h0, h1, h2, h3] at h
  · intro hz
    rw [e, hz]
    rfl

end ProjModel.Gen.projections.gridshift
