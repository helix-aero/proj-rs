import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift`: cells, interpolations, envelopes -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-! ## Interpolations -/

/-- The four weights rebuild every `A + Bx + Cy + Dxy`: the nodes, the affine fields, and the edges shared by two
cells. -/
theorem bilinear_exact (A B C D x y : ℝ) :
    bilinear x y A (A + B) (A + C) (A + B + C + D) = A + B * x + C * y + D * x * y := by
  simp only [bilinear, id_run, id_pure, num_add, num_sub, num_mul, one_lit]; ring

/-- At the four nodes the answer is the node. -/
theorem bilinear_nodes (v00 v10 v01 v11 : ℝ) :
    bilinear 0 0 v00 v10 v01 v11 = v00 ∧ bilinear 1 0 v00 v10 v01 v11 = v10 ∧
    bilinear 0 1 v00 v10 v01 v11 = v01 ∧ bilinear 1 1 v00 v10 v01 v11 = v11 := by
  simp [bilinear, one_lit]

/-- Inside a cell the answer is between the smallest and the greatest of its nodes. -/
theorem bilinear_between (fx fy v00 v10 v01 v11 lo hi : ℝ) (hx0 : 0 ≤ fx) (hx1 : fx ≤ 1) (hy0 : 0 ≤ fy) (hy1 : fy ≤ 1)
    (h00 : lo ≤ v00 ∧ v00 ≤ hi) (h10 : lo ≤ v10 ∧ v10 ≤ hi) (h01 : lo ≤ v01 ∧ v01 ≤ hi) (h11 : lo ≤ v11 ∧ v11 ≤ hi) :
    lo ≤ bilinear fx fy v00 v10 v01 v11 ∧ bilinear fx fy v00 v10 v01 v11 ≤ hi := by
  have e : bilinear fx fy v00 v10 v01 v11 = (1 - fx) * (1 - fy) * v00 + fx * (1 - fy) * v10 + (1 - fx) * fy * v01 + fx * fy * v11 := by
    simp only [bilinear, id_run, id_pure, num_add, num_sub, num_mul, one_lit]
  have a : 0 ≤ (1 - fx) * (1 - fy) := mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ fx * (1 - fy) := mul_nonneg hx0 (by linarith)
  have c : 0 ≤ (1 - fx) * fy := mul_nonneg (by linarith) hy0
  have d : 0 ≤ fx * fy := mul_nonneg hx0 hy0
  rw [e]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h00.1 a, mul_le_mul_of_nonneg_left h10.1 b, mul_le_mul_of_nonneg_left h01.1 c, mul_le_mul_of_nonneg_left h11.1 d]
  · nlinarith [mul_le_mul_of_nonneg_left h00.2 a, mul_le_mul_of_nonneg_left h10.2 b, mul_le_mul_of_nonneg_left h01.2 c, mul_le_mul_of_nonneg_left h11.2 d]

/-- The parabola through three nodes: exact at `0`, `1`, `2`, and on every polynomial of degree two. -/
theorem quadratic_exact (a b c t : ℝ) : quadratic t a (a + b + c) (a + 2 * b + 4 * c) = a + b * t + c * t ^ 2 := by
  simp only [quadratic, num_add, num_sub, num_mul, one_lit]; norm_num; ring

/-! ## The index of a cell -/

theorem floor_i32_spec (v : ℝ) (h0 : 0 ≤ v) (h1 : v < 2147483647) : floor_i32 v = ⌊v⌋ := by
  have hf0 : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr h0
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

/-- `snap_index`: a cell that exists, with its four nodes in the grid, a fraction between 0 and 1, and a place
moved by `1e-4` of a cell at most. -/
theorem snap_index_spec (i n j : ℤ) (f g : ℝ) (hn : 2 ≤ n) (h0 : 0 ≤ f) (h1 : f < 1) (h : snap_index i f n = some (j, g)) :
    0 ≤ j ∧ j + 1 < n ∧ 0 ≤ g ∧ g ≤ 1 ∧ |((j : ℝ) + g) - ((i : ℝ) + f)| ≤ 1.0e-4 := by
  simp only [snap_index, num_gt, num_lt, num_sub, num_mul, REL, zero_lit, one_lit] at h
  split_ifs at h with a b c d
  · cases h
    refine ⟨le_refl _, by omega, le_refl _, zero_le_one, ?_⟩
    obtain ⟨rfl, b⟩ := b
    norm_num at b ⊢
    rw [abs_le]; constructor <;> linarith
  · cases h
    refine ⟨by omega, by omega, zero_le_one, le_refl _, ?_⟩
    norm_num at d ⊢
    rw [abs_le]; constructor <;> linarith
  · cases h
    exact ⟨by omega, by omega, h0, h1.le, by norm_num⟩

/-- A point inside the grid is never refused, and keeps its cell. -/
theorem snap_index_inside (i n : ℤ) (f : ℝ) (h0 : 0 ≤ i) (h1 : i + 1 < n) : snap_index i f n = some (i, f) := by
  simp only [snap_index]
  rw [if_neg (by omega), if_neg (by omega)]

/-- On a grid of one node the code gives the cell `-1`: `Node::value` and `index` refuse it afterwards. PROJ 9.9.1
does the same `--` without the check. -/
theorem snap_index_single (f : ℝ) (h : f < 1.0e-4) : snap_index 0 f 1 = some (-1, 1) := by
  simp only [snap_index, num_gt, num_lt, num_sub, num_mul, REL, zero_lit, one_lit]
  rw [if_neg (by omega), if_pos (by omega), if_pos ⟨by omega, by norm_num at h ⊢; exact h⟩]
  norm_num

/-- Out of the grid, out of the bands: nothing, whatever the samples hold. -/
theorem Node.value_none (node : Node ℝ) (sample x y : ℤ) (h : x < 0 ∨ y < 0 ∨ node.width ≤ x ∨ node.height ≤ y ∨ node.spp ≤ sample) :
    node.value sample x y = none := by
  unfold Node.value
  rw [if_pos (by omega)]

/-! ## Envelopes -/

theorem point_in_projected (e : Extent ℝ) (hg : e.geographic = false) (x y eps : ℝ) :
    point_in e x y eps = true ↔ e.south ≤ y + eps ∧ y - eps ≤ e.north ∧ e.west ≤ x + eps ∧ x - eps ≤ e.east := by
  simp only [point_in, Extent.full_world, hg, num_add, num_sub, num_ge, num_le, id_run, id_pure, Bool.false_and, Bool.false_eq_true, if_false]
  by_cases h : e.south ≤ y + eps ∧ y - eps ≤ e.north
  · rw [if_neg (not_not.mpr h)]; simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
  · rw [if_pos h]; simp only [Bool.false_eq_true, false_iff]; tauto

/-- Every point of the envelope is found in it, geographic or not. -/
theorem point_in_of_mem (e : Extent ℝ) (x y eps : ℝ) (he : 0 ≤ eps) (h1 : e.south ≤ y) (h2 : y ≤ e.north) (h3 : e.west ≤ x) (h4 : x ≤ e.east) :
    point_in e x y eps = true := by
  simp only [point_in, num_add, num_sub, num_ge, num_le, num_lt, num_gt, id_run, id_pure]
  rw [if_neg (not_not.mpr ⟨by linarith, by linarith⟩), if_neg (by linarith : ¬ x + eps < e.west), if_neg (by linarith : ¬ e.east < x - eps)]
  have : (decide (e.west ≤ x + eps) && decide (x - eps ≤ e.east)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> linarith
  split_ifs <;> first | rfl | exact this

/-- A geographic envelope says yes only when the point, moved by a whole turn or not at all, is in it. -/
theorem point_in_sound (e : Extent ℝ) (hw : e.full_world = false) (x y eps : ℝ) (h : point_in e x y eps = true) :
    e.south ≤ y + eps ∧ y - eps ≤ e.north ∧ ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ e.west ≤ x + 2 * Real.pi * k + eps ∧ x + 2 * Real.pi * k - eps ≤ e.east := by
  simp only [point_in, hw, num_add, num_sub, num_ge, num_le, num_lt, num_gt, id_run, id_pure, tau_real, Bool.false_eq_true, if_false] at h
  by_cases h1 : e.south ≤ y + eps ∧ y - eps ≤ e.north
  swap
  · rw [if_pos h1] at h; cases h
  rw [if_neg (not_not.mpr h1)] at h
  split_ifs at h with h2 h3 h4 <;> rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  · exact ⟨h1.1, h1.2, 1, by norm_num, le_refl _, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨h1.1, h1.2, -1, le_refl _, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨h1.1, h1.2, 0, by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
  · exact ⟨h1.1, h1.2, 0, by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩

/-- `contains` is the inclusion of the envelopes: an order, but for the equality of the other fields. -/
theorem contains_trans (a b c : Extent ℝ) (h1 : a.contains b = true) (h2 : b.contains c = true) : a.contains c = true := by
  simp only [Extent.contains, Bool.and_eq_true, decide_eq_true_eq, num_ge, num_le] at *
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith [h1.1.1.1, h1.1.1.2, h1.1.2, h1.2, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2]

theorem contains_refl (a : Extent ℝ) : a.contains a = true := by simp [Extent.contains]

/-- A nested grid is only searched where its parent is found. -/
theorem contains_point (a b : Extent ℝ) (h : a.contains b = true) (x y : ℝ) (h1 : b.south ≤ y) (h2 : y ≤ b.north) (h3 : b.west ≤ x)
    (h4 : x ≤ b.east) : point_in a x y 0 = true := by
  simp only [Extent.contains, Bool.and_eq_true, decide_eq_true_eq, num_ge, num_le] at h
  exact point_in_of_mem a x y 0 (le_refl _) (by linarith [h.1.2]) (by linarith [h.2]) (by linarith [h.1.1.1]) (by linarith [h.1.1.2])

/-- `wrap_mod` is the remainder in `[0, width)`, by a whole number of widths. -/
theorem wrap_mod_spec (v w : ℝ) (hw : 0 < w) : 0 ≤ wrap_mod v w ∧ wrap_mod v w < w ∧ ∃ k : ℤ, wrap_mod v w = v + w * k := by
  obtain ⟨⟨k1, e1⟩, b1, -⟩ := rem_spec (v + w) w hw
  obtain ⟨⟨k2, e2⟩, b2, p2, -⟩ := rem_spec (Num.rem (v + w) w + w) w hw
  have e : wrap_mod v w = Num.rem (Num.rem (v + w) w + w) w := rfl
  rw [e]
  refine ⟨p2 (by linarith [(abs_lt.mp b1).1]), (abs_lt.mp b2).2, 2 - k1 - k2, ?_⟩
  rw [e2, e1]; push_cast; ring

/-! ## A grid that holds an affine field gives it back -/

theorem h_interpolate_affine (node : Node ℝ) (a b c a' b' c' east north : ℝ)
    (hw : node.width ≤ 2147483647) (hh : node.height ≤ 2147483647) (hx : 0 < node.extent.res_x) (hy : 0 < node.extent.res_y)
    (nodes : ∀ i j : ℤ, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → h_corner node i j = some (a + b * i + c * j, a' + b' * i + c' * j))
    (e0 : 0 ≤ east) (e1 : east / node.extent.res_x < node.width - 1) (n0 : 0 ≤ north) (n1 : north / node.extent.res_y < node.height - 1) :
    h_interpolate node east north = some
      (a + b * (east / node.extent.res_x) + c * (north / node.extent.res_y), a' + b' * (east / node.extent.res_x) + c' * (north / node.extent.res_y)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = east / node.extent.res_x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = north / node.extent.res_y := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hX] at e1 ⊢
  rw [← hY] at n1 ⊢
  have hwR : (node.width : ℝ) ≤ 2147483647 := by exact_mod_cast hw
  have hhR : (node.height : ℝ) ≤ 2147483647 := by exact_mod_cast hh
  have ix0 : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
  have iy0 : (0 : ℤ) ≤ ⌊Y⌋ := Int.floor_nonneg.mpr Y0
  have ix1 : ⌊X⌋ + 1 < node.width := by
    have : ⌊X⌋ < node.width - 1 := by rw [Int.floor_lt]; push_cast; exact e1
    omega
  have iy1 : ⌊Y⌋ + 1 < node.height := by
    have : ⌊Y⌋ < node.height - 1 := by rw [Int.floor_lt]; push_cast; exact n1
    omega
  unfold h_interpolate
  simp only [num_div, ← hX, ← hY, floor_i32_spec X X0 (by linarith), floor_i32_spec Y Y0 (by linarith), num_ofInt, num_sub,
    snap_index_inside _ _ _ ix0 ix1, snap_index_inside _ _ _ iy0 iy1, Option.bind_eq_bind, Option.bind_some,
    nodes ⌊X⌋ ⌊Y⌋ ix0 (by omega) iy0 (by omega), nodes (⌊X⌋ + 1) ⌊Y⌋ (by omega) ix1 iy0 (by omega),
    nodes ⌊X⌋ (⌊Y⌋ + 1) ix0 (by omega) (by omega) iy1, nodes (⌊X⌋ + 1) (⌊Y⌋ + 1) (by omega) ix1 (by omega) iy1,
    num_add, num_mul, one_lit, Option.some.injEq, Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- `vgridshift` there and back at one point of one set of grids: the height comes back, longitude and latitude do not
move but for whole turns. -/
theorem Vertical.round_trip (self : Vertical ℝ) (sets : Array (GridSet ℝ)) (c q : Gen.engine.Coord ℝ) (hx : |c.x| ≤ Real.pi)
    (h : self.shift sets c .Forward = .ok q) : self.shift sets q .Inverse = .ok c := by
  have en : ∀ r, enter self.prepare .Forward c = .ok r → r = c := by
    intro r hr
    simp only [enter, geographic_in, num_isFinite, Bool.and_self, not_true, or_self, if_false, num_abs, num_pi, num_gt, not_lt.mpr hx, except_throw,
      except_pure, num_add, num_div, show (2.0 : ℝ) = 2 by norm_num] at hr
    split_ifs at hr <;> cases hr <;> rfl
  have wrap : angle.adjlon c.x = c.x := by rw [angle.adjlon_eq, if_pos (by norm_num; linarith)]
  have en' : ∀ z t, enter self.prepare .Inverse ⟨c.x, c.y, z, t⟩ = .ok ⟨c.x, c.y, z, t⟩ := by
    intro z t
    simp only [enter, num_isFinite, Bool.and_self, not_true, if_false, wrap, ite_self]
  unfold Vertical.shift at h ⊢
  simp only [except_pure, except_throw] at h ⊢
  by_cases hw : in_window self.t_final self.t_epoch c.t = true
  swap
  · simp only [hw, not_false_eq_true, if_true] at h
    cases h
    rw [if_pos hw]
  simp only [hw, not_true, if_false] at h
  obtain ⟨p, h1, -⟩ := bind_eq_ok h
  rw [en p h1] at h1
  rw [h1, except_bind_ok] at h
  by_cases he : sets.isEmpty = true
  · simp only [he, if_true] at h
    cases h
    simp only [hw, not_true, if_false, en', except_bind_ok, he, if_true]
  simp only [he, if_false] at h
  cases hf : find_vertical sets c.x c.y with
  | none => rw [hf] at h; cases h
  | some l =>
    simp only [hf] at h
    cases l with
    | Null =>
      cases h
      simp only [hw, not_true, if_false, en', except_bind_ok, he, hf, Bool.false_eq_true]
    | At set id' =>
      simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨v, h2, h⟩ := bind_eq_ok h
      cases h
      simp only [hw, not_true, if_false, he, if_true, num_sub, num_add, num_mul, Bool.false_eq_true]
      rw [en', except_bind_ok]
      simp only [hf, h2, except_bind_ok, add_sub_cancel_right]

end ProjModel.Gen.projections.gridshift
