import ProjProofs.Projections.Gridshift
import ProjProofs.Projections.GridSample

/-! # `hgridshift`: the shift on a closed cell, so it is continuous across cells and exact at every node -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The bilinear value of the cell `(i, j)` of the node values `v`, at the fractions `(fx, fy)`. -/
noncomputable def GridInv.cell (v : ℤ → ℤ → ℝ) (i j : ℤ) (fx fy : ℝ) : ℝ :=
  bilinear fx fy (v i j) (v (i + 1) j) (v i (j + 1)) (v (i + 1) (j + 1))

open GridInv

theorem GridInv.cell_eq (v : ℤ → ℤ → ℝ) (i j : ℤ) (fx fy : ℝ) :
    cell v i j fx fy = (1 - fx) * (1 - fy) * v i j + fx * (1 - fy) * v (i + 1) j + (1 - fx) * fy * v i (j + 1)
      + fx * fy * v (i + 1) (j + 1) := by
  simp only [cell, bilinear, id_run, id_pure, num_sub, num_mul, num_add, one_lit]

private theorem axis (i w : ℤ) (X : ℝ) (i0 : 0 ≤ i) (i1 : i + 1 < w) (hw : w ≤ 2147483647) (lo : (i : ℝ) ≤ X)
    (hi : X ≤ i + 1) :
    ∃ k : ℤ, ∃ f : ℝ, snap_index (floor_i32 X) (X - (floor_i32 X : ℝ)) w = some (k, f) ∧
      ((k = i ∧ f = X - i) ∨ (k = i + 1 ∧ f = 0 ∧ X = i + 1 ∧ i + 2 < w)) := by
  have iR : (0 : ℝ) ≤ i := by exact_mod_cast i0
  have wR : (i : ℝ) + 2 ≤ 2147483647 := by exact_mod_cast (show i + 2 ≤ 2147483647 by omega)
  have X0 : 0 ≤ X := le_trans iR lo
  rcases lt_or_eq_of_le hi with h | h
  · have fl : ⌊X⌋ = i := Int.floor_eq_iff.mpr ⟨lo, h⟩
    rw [floor_i32_spec X X0 (by linarith), fl]
    exact ⟨i, X - i, snap_index_inside _ _ _ i0 i1, Or.inl ⟨rfl, rfl⟩⟩
  · have fl : ⌊X⌋ = i + 1 := by
      rw [h]
      exact_mod_cast Int.floor_intCast (R := ℝ) (i + 1)
    rw [floor_i32_spec X X0 (by linarith), fl]
    have z : X - ((i + 1 : ℤ) : ℝ) = 0 := by rw [h]; push_cast; ring
    rw [z]
    by_cases c : i + 2 < w
    · exact ⟨i + 1, 0, snap_index_inside _ _ _ (by omega) (by omega), Or.inr ⟨rfl, rfl, h, c⟩⟩
    · refine ⟨i, 1, ?_, Or.inl ⟨rfl, by rw [h]; ring⟩⟩
      simp only [snap_index, num_gt, num_lt, num_sub, num_mul, REL, zero_lit, one_lit]
      rw [if_neg (by omega), if_pos (by omega), if_pos ⟨by omega, by norm_num⟩, add_sub_cancel_right]

/-- On the closed cell `(i, j)` of a grid whose nodes all read, the shift is the bilinear value of its four nodes, in
both bands: the last row and column included. -/
theorem GridInv.h_interpolate_closed_cell (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (i j : ℤ) (east north : ℝ)
    (hw : node.width ≤ 2147483647) (hh : node.height ≤ 2147483647) (hx : 0 < node.extent.res_x)
    (hy : 0 < node.extent.res_y)
    (nodes : ∀ k l : ℤ, 0 ≤ k → k < node.width → 0 ≤ l → l < node.height → h_corner node k l = some (lon k l, lat k l))
    (i0 : 0 ≤ i) (i1 : i + 1 < node.width) (j0 : 0 ≤ j) (j1 : j + 1 < node.height)
    (ex : (i : ℝ) * node.extent.res_x ≤ east) (ex' : east ≤ (i + 1) * node.extent.res_x)
    (ny : (j : ℝ) * node.extent.res_y ≤ north) (ny' : north ≤ (j + 1) * node.extent.res_y) :
    h_interpolate node east north = some
      (cell lon i j (east / node.extent.res_x - i) (north / node.extent.res_y - j),
       cell lat i j (east / node.extent.res_x - i) (north / node.extent.res_y - j)) := by
  obtain ⟨kx, fx, sx, cx⟩ := axis i node.width (east / node.extent.res_x) i0 i1 hw
    ((le_div_iff₀ hx).mpr ex) ((div_le_iff₀ hx).mpr ex')
  obtain ⟨ky, fy, sy, cy⟩ := axis j node.height (north / node.extent.res_y) j0 j1 hh
    ((le_div_iff₀ hy).mpr ny) ((div_le_iff₀ hy).mpr ny')
  have k0 : 0 ≤ kx := by omega
  have k1 : kx + 1 < node.width := by omega
  have l0 : 0 ≤ ky := by omega
  have l1 : ky + 1 < node.height := by omega
  have val : h_interpolate node east north = some (cell lon kx ky fx fy, cell lat kx ky fx fy) := by
    unfold h_interpolate
    simp only [num_div, num_ofInt, num_sub, sx, sy, Option.bind_eq_bind, Option.bind_some,
      nodes kx ky k0 (by omega) l0 (by omega), nodes (kx + 1) ky (by omega) k1 l0 (by omega),
      nodes kx (ky + 1) k0 (by omega) (by omega) l1, nodes (kx + 1) (ky + 1) (by omega) k1 (by omega) l1,
      num_add, num_mul, one_lit, Option.some.injEq, Prod.mk.injEq, cell_eq]
  rw [val]
  have same : ∀ v : ℤ → ℤ → ℝ,
      cell v kx ky fx fy = cell v i j (east / node.extent.res_x - i) (north / node.extent.res_y - j) := by
    intro v
    rw [cell_eq, cell_eq]
    rcases cx with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ex1, _⟩ <;> rcases cy with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ey1, _⟩
    · rfl
    · rw [ey1]; ring
    · rw [ex1]; ring
    · rw [ex1, ey1]; ring
  rw [same lon, same lat]

/-- The shift at a node of the grid is the value of that node, the last row and column included. -/
theorem GridInv.h_interpolate_node (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (k l : ℤ)
    (hw : node.width ≤ 2147483647) (hh : node.height ≤ 2147483647) (w2 : 2 ≤ node.width) (h2 : 2 ≤ node.height)
    (hx : 0 < node.extent.res_x) (hy : 0 < node.extent.res_y)
    (nodes : ∀ k l : ℤ, 0 ≤ k → k < node.width → 0 ≤ l → l < node.height → h_corner node k l = some (lon k l, lat k l))
    (k0 : 0 ≤ k) (k1 : k < node.width) (l0 : 0 ≤ l) (l1 : l < node.height) :
    h_interpolate node (k * node.extent.res_x) (l * node.extent.res_y) = some (lon k l, lat k l) := by
  obtain ⟨i, i0, i1, ci⟩ : ∃ i, 0 ≤ i ∧ i + 1 < node.width ∧ (k = i ∨ k = i + 1) := by
    by_cases c : k + 1 < node.width
    · exact ⟨k, k0, c, Or.inl rfl⟩
    · exact ⟨k - 1, by omega, by omega, Or.inr (by ring)⟩
  obtain ⟨j, j0, j1, cj⟩ : ∃ j, 0 ≤ j ∧ j + 1 < node.height ∧ (l = j ∨ l = j + 1) := by
    by_cases c : l + 1 < node.height
    · exact ⟨l, l0, c, Or.inl rfl⟩
    · exact ⟨l - 1, by omega, by omega, Or.inr (by ring)⟩
  have a : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
  have a' : (k : ℝ) ≤ i + 1 := by exact_mod_cast (show k ≤ i + 1 by omega)
  have b : (j : ℝ) ≤ l := by exact_mod_cast (show j ≤ l by omega)
  have b' : (l : ℝ) ≤ j + 1 := by exact_mod_cast (show l ≤ j + 1 by omega)
  rw [h_interpolate_closed_cell node lon lat i j _ _ hw hh hx hy nodes i0 i1 j0 j1
    (mul_le_mul_of_nonneg_right a hx.le) (mul_le_mul_of_nonneg_right a' hx.le)
    (mul_le_mul_of_nonneg_right b hy.le) (mul_le_mul_of_nonneg_right b' hy.le)]
  rw [mul_div_cancel_right₀ _ hx.ne', mul_div_cancel_right₀ _ hy.ne']
  have corner : ∀ v : ℤ → ℤ → ℝ, cell v i j (k - i) (l - j) = v k l := by
    intro v
    rw [cell_eq]
    rcases ci with rfl | rfl <;> rcases cj with rfl | rfl <;> push_cast <;> ring
  rw [corner lon, corner lat]

end ProjModel.Gen.projections.gridshift
