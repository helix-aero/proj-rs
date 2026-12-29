import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift`: which grid answers -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The set and the grid that a hit stands for. -/
private def located (set : GridSet ℝ) : Hit → Located ℝ
  | .Null => .Null
  | .Grid id => .At set id

/-- `find_horizontal` answers with the first set, in the order of `+grids`, that locates the point; later sets are
not looked at. -/
theorem find_horizontal_first (sets : Array (GridSet ℝ)) (x y : ℝ) :
    find_horizontal sets x y = sets.toList.findSome? (fun s => (s.locate x y .Horizontal).map (located s)) := by
  unfold find_horizontal
  simp only [← Array.forIn_toList, id_run]
  induction sets.toList with
  | nil => rfl
  | cons s l ih =>
    rw [List.forIn_cons, List.findSome?_cons]
    cases h : s.locate x y .Horizontal with
    | none => simp only [h]; exact ih
    | some hit => cases hit <;> rfl

/-- `find_vertical`: the same, with no tolerance on the edges. -/
theorem find_vertical_first (sets : Array (GridSet ℝ)) (x y : ℝ) :
    find_vertical sets x y = sets.toList.findSome? (fun s => (s.locate x y .Strict).map (located s)) := by
  unfold find_vertical
  simp only [← Array.forIn_toList, id_run]
  induction sets.toList with
  | nil => rfl
  | cons s l ih =>
    rw [List.forIn_cons, List.findSome?_cons]
    cases h : s.locate x y .Strict with
    | none => simp only [h]; exact ih
    | some hit => cases hit <;> rfl

/-- The tolerance of a root: the epsilon of its own extent for a horizontal shift, none for a vertical one. -/
private noncomputable def rootEps (self : GridSet ℝ) (mode : Eps) (root : ℤ) : ℝ :=
  match mode with
  | .Horizontal => (Rs.idx self.nodes root).extent.epsilon
  | .Strict => 0.0

/-- A set that is not the null grid takes the first of its roots whose extent holds the point, and answers with
what `deepest` finds under it. No root, no answer. -/
theorem locate_first_root (self : GridSet ℝ) (x y : ℝ) (mode : Eps) (hn : self.null = false) :
    self.locate x y mode = (self.roots.toList.find? (fun r => point_in (Rs.idx self.nodes r).extent x y (rootEps self mode r))).map
      (fun r => Hit.Grid (self.deepest r x y mode)) := by
  unfold GridSet.locate
  rw [if_neg (by simp [hn])]
  simp only [← Array.forIn_toList, id_run]
  cases mode <;> simp only [rootEps] <;> induction self.roots.toList with
  | nil => rfl
  | cons r l ih =>
    rw [List.forIn_cons, List.find?_cons]
    first
    | (cases h : point_in (Rs.idx self.nodes r).extent x y (Rs.idx self.nodes r).extent.epsilon with
       | false => simp only [h]; exact ih
       | true => simp only [h]; rfl)
    | (cases h : point_in (Rs.idx self.nodes r).extent x y 0.0 with
       | false => simp only [h]; exact ih
       | true => simp only [h]; rfl)

/-- The null grid holds every point. -/
theorem locate_null (self : GridSet ℝ) (x y : ℝ) (mode : Eps) (hn : self.null = true) : self.locate x y mode = some .Null := by
  unfold GridSet.locate
  rw [if_pos hn]
  rfl

/-! ## The extent of a grid -/

/-- A box that `Extent::try_new` accepts has ordered sides, resolutions above `1e-10` and, when geographic,
angles within `4π` of longitude and `π + 1e-5` of latitude; what it builds holds these values and the inverse
resolutions that the sampling multiplies by. -/
theorem Extent.try_new_spec (d : Domain) (w s e n rx ry : ℝ) (ext : Extent ℝ) (h : Extent.try_new d w s e n rx ry = .ok ext) :
    (w < e ∧ s < n ∧ 1.0e-10 < rx ∧ 1.0e-10 < ry) ∧
    (d = .Geographic → |w| ≤ 4 * Real.pi ∧ |e| ≤ 4 * Real.pi ∧ |n| ≤ Real.pi + 1.0e-5 ∧ |s| ≤ Real.pi + 1.0e-5) ∧
    ext.west = w ∧ ext.south = s ∧ ext.east = e ∧ ext.north = n ∧ ext.res_x = rx ∧ ext.res_y = ry ∧
    ext.inv_x * rx = 1 ∧ ext.inv_y * ry = 1 ∧ (ext.geographic = true ↔ d = .Geographic) := by
  unfold Extent.try_new at h
  simp only [except_pure, except_throw, num_lt, num_le, num_gt, num_abs, num_pi, num_add, num_mul, num_div] at h
  split_ifs at h with c <;> cases h
  obtain ⟨⟨⟨⟨a, we⟩, sn⟩, hx⟩, hy⟩ := c
  have px : (0 : ℝ) < rx := lt_trans (by norm_num) hx
  have py : (0 : ℝ) < ry := lt_trans (by norm_num) hy
  refine ⟨⟨we, sn, hx, hy⟩, fun hd => ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, by simp⟩
  · simp [hd, show (4.0 : ℝ) = 4 by norm_num] at a
    exact ⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩
  · rw [one_lit]; exact one_div_mul_cancel px.ne'
  · rw [one_lit]; exact one_div_mul_cancel py.ne'

end ProjModel.Gen.projections.gridshift
