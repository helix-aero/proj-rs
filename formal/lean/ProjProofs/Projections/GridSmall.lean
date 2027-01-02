import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.ntv1.s00
import ProjModel.Gen.projections.gridshift.ntv2.s00
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.models.deformation_generic.s07

/-! # Grid headers, chunk sizes, velocity bands -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections

open LotC

private theorem trunc_ok (v : ℝ) (c : ¬ (v < 0 ∨ 2147483647 < v)) :
    0 ≤ v ∧ v ≤ 2147483647 ∧ Rs.satInt (-2147483648) 2147483647 v = ⌊v⌋ := by
  rw [not_or, not_lt, not_lt] at c
  obtain ⟨a, b⟩ := c
  refine ⟨a, b, ?_⟩
  have f0 : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr a
  have f1 : ⌊v⌋ ≤ 2147483647 := by
    have : (⌊v⌋ : ℝ) ≤ 2147483647 := le_trans (Int.floor_le v) b
    exact_mod_cast this
  unfold Rs.satInt
  simp only [num_toInt, if_pos a]
  omega

/-- A record count read from an NTv1 header is accepted only in `[0, i32::MAX]`, and is the floor. -/
theorem gridshift.ntv1.trunc_positive_spec (v : ℝ) (n : ℤ) (h : gridshift.ntv1.trunc_positive v = .ok n) :
    0 ≤ v ∧ v ≤ 2147483647 ∧ n = ⌊v⌋ := by
  unfold gridshift.ntv1.trunc_positive at h
  simp [zero_lit, except_pure, except_throw] at h
  split_ifs at h with c
  · cases h
  · cases h
    exact trunc_ok v c

/-- The same for NTv2. -/
theorem gridshift.ntv2.trunc_positive_spec (v : ℝ) (n : ℤ) (h : gridshift.ntv2.trunc_positive v = .ok n) :
    0 ≤ v ∧ v ≤ 2147483647 ∧ n = ⌊v⌋ := by
  unfold gridshift.ntv2.trunc_positive at h
  simp [zero_lit, except_pure, except_throw] at h
  split_ifs at h with c
  · cases h
  · cases h
    exact trunc_ok v c

/-- The part of a chunk inside the image is never larger than a tile and never negative, so the length expected of a
strip or a tile is at most that of a full one. -/
theorem gridshift.tiles.Geometry.expected_len_le (g : gridshift.tiles.Geometry) (chunk : ℤ) (hw : 0 ≤ g.tile_w)
    (hh : 0 ≤ g.tile_h) (hs : 0 ≤ g.chunk_spp) :
    0 ≤ g.expected_len (α := ℝ) chunk ∧ g.expected_len (α := ℝ) chunk ≤ g.tile_w * g.tile_h * g.chunk_spp := by
  unfold gridshift.tiles.Geometry.expected_len
  cases g.layout with
  | Tiles => exact ⟨mul_nonneg (mul_nonneg hw hh) hs, le_refl _⟩
  | Strips =>
    have d : 0 ≤ (g.data_dims (α := ℝ) chunk).1 ∧ (g.data_dims (α := ℝ) chunk).1 ≤ g.tile_w ∧
        0 ≤ (g.data_dims (α := ℝ) chunk).2 ∧ (g.data_dims (α := ℝ) chunk).2 ≤ g.tile_h := by
      simp only [gridshift.tiles.Geometry.data_dims, Rs.imin, Rs.imax]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    obtain ⟨a, b, c, e⟩ := d
    exact ⟨mul_nonneg (mul_nonneg a c) hs, mul_le_mul_of_nonneg_right (mul_le_mul b e c hw) hs⟩

/-- The velocity bands a deformation grid answers with have an east component in millimetres per year, or without
a unit: any other unit is refused. -/
theorem models.deformation_generic.velocity_bands_unit (grid : gridshift.public'.Grid ℝ) (r : ℤ × ℤ × ℤ)
    (h : models.deformation_generic.velocity_bands grid = .ok r) :
    (grid.unit (α := ℝ) r.1).isEmpty = true ∨ grid.unit r.1 = "millimetres per year" := by
  unfold models.deformation_generic.velocity_bands at h
  dsimp only at h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  obtain ⟨e, n, u⟩ := s
  dsimp only at h
  split_ifs at h with c
  · cases h
  have er : r.1 = e := by cases h <;> rfl
  rw [er]
  by_cases a : (grid.unit (α := ℝ) e).isEmpty = true
  · exact Or.inl a
  · right
    by_contra b
    exact absurd (And.intro a b) c

end ProjModel.Gen.projections
