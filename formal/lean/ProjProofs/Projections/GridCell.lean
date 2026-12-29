import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift`: the cell a horizontal shift is read from -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

private theorem floor_range (v : ℝ) (h0 : -2147483648 ≤ v) (h1 : v < 2147483647) : floor_i32 v = ⌊v⌋ := by
  by_cases hv : 0 ≤ v
  · have hf0 : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr hv
    have hf1 : ⌊v⌋ < 2147483647 := by rw [Int.floor_lt]; exact_mod_cast h1
    have r0 : (0 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hf0
    have r1 : (⌊v⌋ : ℝ) < 2147483647 := by exact_mod_cast hf1
    unfold floor_i32
    simp only [num_isFinite, not_true, if_false, num_floor, num_le, num_lt, num_ge, num_gt, zero_lit, num_ofInt, if_true, id_run, id_pure,
      show (2147483647.0 : ℝ) = 2147483647 by norm_num]
    rw [if_neg (by simp [r0, r1]), if_neg]
    · exact satInt_int _ _ _ (by omega) (by omega)
    · push Not
      constructor
      · push_cast; linarith
      · push_cast; linarith
  have hf0 : (-2147483648 : ℤ) ≤ ⌊v⌋ := by rw [Int.le_floor]; exact_mod_cast h0
  have hf1 : ⌊v⌋ < 0 := by rw [Int.floor_lt]; push_cast; linarith
  have r0 : (-2147483648 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hf0
  have r1 : (⌊v⌋ : ℝ) < 0 := by exact_mod_cast hf1
  unfold floor_i32
  simp only [num_isFinite, not_true, if_false, num_floor, num_le, num_lt, num_ge, num_gt, zero_lit, num_ofInt, if_true, id_run, id_pure,
    show (2147483647.0 : ℝ) = 2147483647 by norm_num]
  rw [if_neg (fun h => by linarith [h.2]), if_neg]
  · exact satInt_int _ _ _ (by omega) (by omega)
  · push Not
    constructor
    · push_cast; linarith
    · push_cast; linarith

private theorem snap_near (i n j : ℤ) (f g : ℝ) (h0 : 0 ≤ f) (h1 : f < 1) (h : snap_index i f n = some (j, g)) :
    0 ≤ g ∧ g ≤ 1 ∧ |((j : ℝ) + g) - ((i : ℝ) + f)| ≤ 1.0e-4 := by
  simp only [snap_index, num_gt, num_lt, num_sub, num_mul, REL, zero_lit, one_lit] at h
  split_ifs at h with a b c d
  · cases h
    refine ⟨le_refl _, zero_le_one, ?_⟩
    obtain ⟨rfl, b⟩ := b
    norm_num at b ⊢
    rw [abs_le]; constructor <;> linarith
  · cases h
    refine ⟨zero_le_one, le_refl _, ?_⟩
    norm_num at d ⊢
    rw [abs_le]; constructor <;> linarith
  · cases h
    exact ⟨h0, h1.le, by norm_num⟩

private theorem corner_inside (node : Node ℝ) (x y : ℤ) (p : ℝ × ℝ) (h : h_corner node x y = some p) :
    0 ≤ x ∧ x < node.width ∧ 0 ≤ y ∧ y < node.height := by
  have v : ∀ s w, node.value s x y = some w → 0 ≤ x ∧ x < node.width ∧ 0 ≤ y ∧ y < node.height := by
    intro s w hw
    unfold Node.value at hw
    split_ifs at hw with c
    all_goals first | omega | (cases hw; done)
  unfold h_corner at h
  cases hs : node.horizontal with
  | none => rw [hs] at h; cases h
  | some spec =>
    rw [hs] at h
    cases hl : node.value spec.lat x y with
    | none => simp [hl] at h
    | some l => exact v _ _ hl

/-- A horizontal shift comes from a cell whose four nodes are in the grid; its fractions are in `[0, 1]`, it is at
most `1e-4` of a cell away from the point asked, and both components are the bilinear value of the four corners. Grid
coordinates within `i32`. -/
theorem h_interpolate_cell (node : Node ℝ) (east north : ℝ) (r : ℝ × ℝ)
    (bx : -2147483648 ≤ east / node.extent.res_x ∧ east / node.extent.res_x < 2147483647)
    (by' : -2147483648 ≤ north / node.extent.res_y ∧ north / node.extent.res_y < 2147483647)
    (h : h_interpolate node east north = some r) :
    ∃ i j : ℤ, ∃ fx fy : ℝ, ∃ c00 c10 c01 c11 : ℝ × ℝ,
      (0 ≤ i ∧ i + 1 < node.width) ∧ (0 ≤ j ∧ j + 1 < node.height) ∧ (0 ≤ fx ∧ fx ≤ 1) ∧ (0 ≤ fy ∧ fy ≤ 1) ∧
      |(i : ℝ) + fx - east / node.extent.res_x| ≤ 1.0e-4 ∧ |(j : ℝ) + fy - north / node.extent.res_y| ≤ 1.0e-4 ∧
      h_corner node i j = some c00 ∧ h_corner node (i + 1) j = some c10 ∧
      h_corner node i (j + 1) = some c01 ∧ h_corner node (i + 1) (j + 1) = some c11 ∧
      r.1 = bilinear fx fy c00.1 c10.1 c01.1 c11.1 ∧ r.2 = bilinear fx fy c00.2 c10.2 c01.2 c11.2 := by
  unfold h_interpolate at h
  simp only [num_div, num_sub, num_ofInt] at h
  generalize east / node.extent.res_x = X at h bx ⊢
  generalize north / node.extent.res_y = Y at h by' ⊢
  rw [floor_range _ bx.1 bx.2, floor_range _ by'.1 by'.2] at h
  have fx0 : 0 ≤ X - (⌊X⌋ : ℝ) := by linarith [Int.floor_le X]
  have fx1 : X - (⌊X⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one X]
  have fy0 : 0 ≤ Y - (⌊Y⌋ : ℝ) := by linarith [Int.floor_le Y]
  have fy1 : Y - (⌊Y⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one Y]
  cases hx : snap_index ⌊X⌋ (X - (⌊X⌋ : ℝ)) node.width with
  | none => rw [hx] at h; cases h
  | some px =>
  obtain ⟨i, fx⟩ := px
  rw [hx] at h
  cases hy : snap_index ⌊Y⌋ (Y - (⌊Y⌋ : ℝ)) node.height with
  | none => rw [hy] at h; cases h
  | some py =>
  obtain ⟨j, fy⟩ := py
  rw [hy] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  have sx := snap_near _ _ _ _ _ fx0 fx1 hx
  have sy := snap_near _ _ _ _ _ fy0 fy1 hy
  have ex : (⌊X⌋ : ℝ) + (X - ⌊X⌋) = X := by ring
  have ey : (⌊Y⌋ : ℝ) + (Y - ⌊Y⌋) = Y := by ring
  rw [ex] at sx
  rw [ey] at sy
  cases h00 : h_corner node i j with
  | none => rw [h00] at h; cases h
  | some c00 =>
  rw [h00] at h
  cases h10 : h_corner node (i + 1) j with
  | none => simp [h10] at h
  | some c10 =>
  cases h01 : h_corner node i (j + 1) with
  | none => simp [h10, h01] at h
  | some c01 =>
  cases h11 : h_corner node (i + 1) (j + 1) with
  | none => simp [h10, h01, h11] at h
  | some c11 =>
  simp only [h10, h01, h11, Option.bind_some, num_add, num_sub, num_mul, one_lit, Option.some.injEq] at h
  subst h
  have a := corner_inside _ _ _ _ h00
  have b := corner_inside _ _ _ _ h11
  refine ⟨i, j, fx, fy, c00, c10, c01, c11, ⟨a.1, b.2.1⟩, ⟨a.2.2.1, b.2.2.2⟩, ⟨sx.1, sx.2.1⟩, ⟨sy.1, sy.2.1⟩, sx.2.2, sy.2.2,
    h00, h10, h01, h11, ?_, ?_⟩ <;> simp only [bilinear, id_run, id_pure, num_add, num_sub, num_mul, one_lit]

end ProjModel.Gen.projections.gridshift
