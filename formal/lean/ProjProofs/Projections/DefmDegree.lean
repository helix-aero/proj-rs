import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjProofs.Projections.ModelsDefmodel

/-! # `defmodel`, offsets in degrees or projected metres: a one component model inside a grid cell -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.defmodel

open LotC Real

/-- The cell index the evaluator picks, for a grid index `i + f` inside a grid of `w` samples. -/
private theorem cell_index (i w : ℤ) (f : ℝ) (i0 : 0 ≤ i) (i1 : i ≤ w - 2) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (last : f = 1 → i = w - 2) (hw : w < 2147483647) :
    Rs.imin (trunc_nonneg ((i : ℝ) + f)) (w - 2) = i := by
  have hi : (i : ℝ) ≤ (w : ℝ) - 2 := by exact_mod_cast i1
  have hw' : (w : ℝ) < 2147483647 := by exact_mod_cast hw
  rw [trunc_nonneg_floor _ (by linarith), Int.floor_intCast_add]
  unfold Rs.imin
  rcases eq_or_lt_of_le f1 with h | h
  · have := last h
    rw [h, Int.floor_one]
    omega
  · rw [Int.floor_eq_iff.mpr (show ((0 : ℤ) : ℝ) ≤ f ∧ f < ((0 : ℤ) : ℝ) + 1 by simpa using ⟨f0, h⟩)]
    omega

/-- The point `(x, y)` lies in the cell `(i, j)` of the grid `g`, at the fractions `(fx, fy)`. -/
structure DefmDegInCell (g : Grid ℝ) (x y : ℝ) (i j : ℤ) (fx fy : ℝ) : Prop where
  ex : (x - g.min_x) / g.res_x = i + fx
  ey : (y - g.min_y) / g.res_y = j + fy
  i0 : 0 ≤ i
  i1 : i ≤ g.width - 2
  j0 : 0 ≤ j
  j1 : j ≤ g.height - 2
  fx0 : 0 ≤ fx
  fx1 : fx ≤ 1
  fy0 : 0 ≤ fy
  fy1 : fy ≤ 1
  lastx : fx = 1 → i = g.width - 2
  lasty : fy = 1 → j = g.height - 2
  wmax : g.width < 2147483647
  hmax : g.height < 2147483647

/-- The point is inside the bounds. -/
def DefmDegInside (b : Bounds ℝ) (x y : ℝ) : Prop := b.minx ≤ x ∧ x ≤ b.maxx ∧ b.miny ≤ y ∧ y ≤ b.maxy

private theorem bbox_inside (x y eps m : ℝ) (p : Pass) (b : Bounds ℝ) (he : 0 ≤ eps) (h : DefmDegInside b x y) :
    bbox_check x y p b eps m = (true, x, y) := by
  obtain ⟨a, b', c, d⟩ := h
  have : ((x ≥ b.minx - eps ∧ x ≤ b.maxx + eps) ∧ y ≥ b.miny - eps) ∧ y ≤ b.maxy + eps :=
    ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  simp only [bbox_check, id_run, id_pure, num_ge, num_le, num_sub, num_add]
  rw [if_pos this]

private theorem loop_idle (x : ℝ) (P : ℝ → Prop) [DecidablePred P] (f : ℝ → ℝ) (h : ¬ P x) :
    forIn (m := Option) [0:Rs.loopFuel] x (fun _ s => if ¬ P s then pure (.done s) else pure (.yield (f s))) = some x := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have n : ∃ k, ([0:Rs.loopFuel] : Std.Legacy.Range).size = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by simp [Std.Legacy.Range.size, Rs.loopFuel])).symm⟩
  obtain ⟨k, hk⟩ := n
  rw [hk, List.range'_succ, List.forIn_cons, if_pos h]
  rfl

/-- **Offsets in degrees.** Geographic CRS, one horizontal component: inside the extents, the time window and a grid
cell, longitude and latitude gain the time factor times the bilinear value of the four node offsets (radians, as the
grid gives them), and the height is unchanged. -/
theorem defm_degree_forward (self : Evaluator ℝ) (c : Component ℝ) (bl : Bool) (set : GridSet ℝ) (g : Grid ℝ)
    (x y z t fx fy : ℝ) (v00 v10 v01 v11 : ℝ × ℝ) (i j : ℤ) (p : Pass)
    (hc : self.model.components = #[c]) (hs : self.slots = #[{ bilinear := bl, grid_set := some set }])
    (hg : self.geographic = true) (hh : self.horizontal_degree = true) (hx : |x| ≤ 1e4)
    (hm : DefmDegInside (self.model.extent.normalized true) x y) (hk : DefmDegInside (c.extent.normalized true) x y)
    (t0 : self.model.time_extent.first.decimal_year ≤ t) (t1 : t ≤ self.model.time_extent.last.decimal_year)
    (hf : c.time_function.evaluate_at t ≠ 0) (hd : c.displacement = .Horizontal)
    (hgrid : set.grid_at x y = some g) (hcell : DefmDegInCell g x y i j fx fy)
    (n00 : g.long_lat_offset i j = some v00) (n10 : g.long_lat_offset (i + 1) j = some v10)
    (n01 : g.long_lat_offset i (j + 1) = some v01) (n11 : g.long_lat_offset (i + 1) (j + 1) = some v11) :
    self.forward x y z t p = some #[x + c.time_function.evaluate_at t *
        (v00.1 * ((1 - fx) * (1 - fy)) + v01.1 * ((1 - fx) * fy) + v10.1 * (fx * (1 - fy)) + v11.1 * (fx * fy)),
      y + c.time_function.evaluate_at t *
        (v00.2 * ((1 - fx) * (1 - fy)) + v01.2 * ((1 - fx) * fy) + v10.2 * (fx * (1 - fy)) + v11.2 * (fx * fy)),
      z] := by
  have nt : ¬ (t < self.model.time_extent.first.decimal_year ∨ t > self.model.time_extent.last.decimal_year) := by
    push Not; exact ⟨t0, t1⟩
  have e10 : (0 : ℝ) ≤ 1.0e-10 := by norm_num
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have hx1 : min (max x (c.extent.normalized true).minx) (c.extent.normalized true).maxx = x := by
    rw [max_eq_left hk.1, min_eq_left hk.2.1]
  have hy1 : min (max y (c.extent.normalized true).miny) (c.extent.normalized true).maxy = y := by
    rw [max_eq_left hk.2.2.1, min_eq_left hk.2.2.2]
  have nw : ¬ (g.width < 2 ∨ g.height < 2) := by
    have := hcell.i0; have := hcell.i1; have := hcell.j0; have := hcell.j1; omega
  have ci := cell_index i g.width fx hcell.i0 hcell.i1 hcell.fx0 hcell.fx1 hcell.lastx hcell.wmax
  have cj := cell_index j g.height fy hcell.j0 hcell.j1 hcell.fy0 hcell.fy1 hcell.lasty hcell.hmax
  have nout : ¬ (((((i : ℝ) + fx < -1.0e-10 ∨ (j : ℝ) + fy < -1.0e-10) ∨
      (i : ℝ) + fx + 1.0 ≥ (g.width : ℝ) + 1.0e-10) ∨ (j : ℝ) + fy + 1.0 ≥ (g.height : ℝ) + 1.0e-10)) := by
    have a : (0 : ℝ) ≤ i := by exact_mod_cast hcell.i0
    have b : (0 : ℝ) ≤ j := by exact_mod_cast hcell.j0
    have c' : (i : ℝ) ≤ (g.width : ℝ) - 2 := by exact_mod_cast hcell.i1
    have d : (j : ℝ) ≤ (g.height : ℝ) - 2 := by exact_mod_cast hcell.j1
    have := hcell.fx0; have := hcell.fx1; have := hcell.fy0; have := hcell.fy1
    rw [one_lit]
    have e : (0 : ℝ) < 1.0e-10 := by norm_num
    push Not; exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  have mx : |x| ≤ (MAX_WRAPPED_LONGITUDE : ℝ) := by
    refine hx.trans (le_of_eq ?_)
    unfold MAX_WRAPPED_LONGITUDE
    norm_num
  have b1 : ¬ (MAX_WRAPPED_LONGITUDE : ℝ) < (self.model.extent.normalized true).minx := by
    have := hm.1; have := le_abs_self x; linarith
  have b2 : ¬ (self.model.extent.normalized true).maxx < -(MAX_WRAPPED_LONGITUDE : ℝ) := by
    have := hm.2.1; have := neg_abs_le x; linarith
  have l1 : ¬ x < (self.model.extent.normalized true).minx - 1.0e-10 := by have := hm.1; linarith
  have l2 : ¬ (self.model.extent.normalized true).maxx + 1.0e-10 < x := by have := hm.2.1; linarith
  have L1 := loop_idle x (fun s => s < (self.model.extent.normalized true).minx - 1.0e-10) (fun s => s + 2.0 * π) l1
  have L2 := loop_idle x (fun s => (self.model.extent.normalized true).maxx + 1.0e-10 < s) (fun s => s - 2.0 * π) l2
  unfold Evaluator.forward
  simp only [hg, if_true, num_abs, num_le, mx, not_true_eq_false, if_false, num_lt, num_gt, num_sub, num_add, num_mul,
    num_pi, num_neg, b1, b2, or_self]
  rw [L1]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [L2]
  simp only [Option.bind_eq_bind, Option.bind_some, bbox_inside _ _ _ _ _ _ e10 hm, not_true_eq_false, if_false, nt,
    hc, hs, ← Array.forIn_toList, Array.toList_zip, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons,
    List.forIn_nil, bbox_inside _ _ _ _ _ _ e10 hk, num_min, num_max, hx1, hy1, num_eq, z0, hf, hgrid, nw,
    num_sub, num_div, num_add, num_mul, num_neg, num_lt, num_ge, dim, num_ofInt, hcell.ex, hcell.ey, nout, ci, cj, hd,
    if_true, reduceCtorEq, hh, Bool.false_eq_true, Cell.read, n00, n10, n01, n11, Option.map_some]
  simp [Cell.first, Cell.second, one_lit, z0]

/-- **Offsets in metres on a projected CRS.** One horizontal `bilinear` component, offsets added: inside the extents,
the time window and a grid cell, easting and northing gain the time factor times the bilinear value of the four node
offsets, and the height is unchanged. -/
theorem defm_projected_forward (self : Evaluator ℝ) (c : Component ℝ) (bl : Bool) (set : GridSet ℝ) (g : Grid ℝ)
    (x y z t fx fy : ℝ) (v00 v10 v01 v11 : ℝ × ℝ) (i j : ℤ) (p : Pass)
    (hc : self.model.components = #[c]) (hs : self.slots = #[{ bilinear := bl, grid_set := some set }])
    (hg : self.geographic = false) (hh : self.horizontal_degree = false) (ha : self.addition = true) (hb : bl = true)
    (hm : DefmDegInside (self.model.extent.normalized false) x y) (hk : DefmDegInside (c.extent.normalized false) x y)
    (t0 : self.model.time_extent.first.decimal_year ≤ t) (t1 : t ≤ self.model.time_extent.last.decimal_year)
    (hf : c.time_function.evaluate_at t ≠ 0) (hd : c.displacement = .Horizontal)
    (hgrid : set.grid_at x y = some g) (hcell : DefmDegInCell g x y i j fx fy)
    (n00 : g.easting_northing_offset i j = some v00) (n10 : g.easting_northing_offset (i + 1) j = some v10)
    (n01 : g.easting_northing_offset i (j + 1) = some v01) (n11 : g.easting_northing_offset (i + 1) (j + 1) = some v11) :
    self.forward x y z t p = some #[x + c.time_function.evaluate_at t *
        (v00.1 * ((1 - fx) * (1 - fy)) + v01.1 * ((1 - fx) * fy) + v10.1 * (fx * (1 - fy)) + v11.1 * (fx * fy)),
      y + c.time_function.evaluate_at t *
        (v00.2 * ((1 - fx) * (1 - fy)) + v01.2 * ((1 - fx) * fy) + v10.2 * (fx * (1 - fy)) + v11.2 * (fx * fy)),
      z] := by
  have nt : ¬ (t < self.model.time_extent.first.decimal_year ∨ t > self.model.time_extent.last.decimal_year) := by
    push Not; exact ⟨t0, t1⟩
  have e5 : (0 : ℝ) ≤ 1.0e-5 := by norm_num
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have hx1 : min (max x (c.extent.normalized false).minx) (c.extent.normalized false).maxx = x := by
    rw [max_eq_left hk.1, min_eq_left hk.2.1]
  have hy1 : min (max y (c.extent.normalized false).miny) (c.extent.normalized false).maxy = y := by
    rw [max_eq_left hk.2.2.1, min_eq_left hk.2.2.2]
  have nw : ¬ (g.width < 2 ∨ g.height < 2) := by
    have := hcell.i0; have := hcell.i1; have := hcell.j0; have := hcell.j1; omega
  have ci := cell_index i g.width fx hcell.i0 hcell.i1 hcell.fx0 hcell.fx1 hcell.lastx hcell.wmax
  have cj := cell_index j g.height fy hcell.j0 hcell.j1 hcell.fy0 hcell.fy1 hcell.lasty hcell.hmax
  have nout : ¬ (((((i : ℝ) + fx < -1.0e-5 ∨ (j : ℝ) + fy < -1.0e-5) ∨
      (i : ℝ) + fx + 1.0 ≥ (g.width : ℝ) + 1.0e-5) ∨ (j : ℝ) + fy + 1.0 ≥ (g.height : ℝ) + 1.0e-5)) := by
    have a : (0 : ℝ) ≤ i := by exact_mod_cast hcell.i0
    have b : (0 : ℝ) ≤ j := by exact_mod_cast hcell.j0
    have c' : (i : ℝ) ≤ (g.width : ℝ) - 2 := by exact_mod_cast hcell.i1
    have d : (j : ℝ) ≤ (g.height : ℝ) - 2 := by exact_mod_cast hcell.j1
    have := hcell.fx0; have := hcell.fx1; have := hcell.fy0; have := hcell.fy1
    rw [one_lit]
    have e : (0 : ℝ) < 1.0e-5 := by norm_num
    push Not; exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  unfold Evaluator.forward
  subst hb
  simp only [hg, Bool.false_eq_true, if_false, bbox_inside _ _ _ _ _ _ e5 hm, not_true_eq_false, nt,
    hc, hs, ← Array.forIn_toList, Array.toList_zip, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons,
    List.forIn_nil, bbox_inside _ _ _ _ _ _ e5 hk, num_min, num_max, hx1, hy1, num_eq, z0, hf, hgrid, nw,
    num_sub, num_div, num_add, num_mul, num_neg, num_lt, num_ge, dim, num_ofInt, hcell.ex, hcell.ey, nout, ci, cj, hd,
    if_true, reduceCtorEq, hh, Cell.read, n00, n10, n01, n11, Option.map_some]
  simp [Cell.first, Cell.second, ha, one_lit, z0]

end ProjModel.Gen.projections.models.defmodel
