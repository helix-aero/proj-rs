import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift`: the bilinear sample of a vertical or XYZ grid -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- `floor_i32` is the floor on the whole `i32` range, negative values included. -/
theorem floor_i32_range (v : ℝ) (h0 : -2147483648 ≤ v) (h1 : v < 2147483647) : floor_i32 v = ⌊v⌋ := by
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

/-- The four weights of `bilinear_sample` are those of `bilinear`, and none is negative in a cell. -/
theorem cell_weights (fx fy : ℝ) (x0 : 0 ≤ fx) (x1 : fx ≤ 1) (y0 : 0 ≤ fy) (y1 : fy ≤ 1) :
    0 ≤ 1 - fx - fy + fx * fy ∧ 0 ≤ fx - fx * fy ∧ 0 ≤ fy - fx * fy ∧ 0 ≤ fx * fy := by
  refine ⟨?_, ?_, ?_, mul_nonneg x0 y0⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)]
  · nlinarith [mul_nonneg x0 (sub_nonneg.mpr y1)]
  · nlinarith [mul_nonneg y0 (sub_nonneg.mpr x1)]

/-- The column the code reads at, before the floor: the longitude moved by a turn, or wrapped on a whole-world grid. -/
noncomputable def gridX (node : Node ℝ) (lon : ℝ) : ℝ :=
  if lon < node.extent.west then
    (if node.extent.full_world = true then wrap_mod ((lon - node.extent.west) * node.extent.inv_x) node.width
     else (lon + 2 * Real.pi - node.extent.west) * node.extent.inv_x)
  else if node.extent.east < lon then
    (if node.extent.full_world = true then wrap_mod ((lon - node.extent.west) * node.extent.inv_x) node.width
     else (lon - 2 * Real.pi - node.extent.west) * node.extent.inv_x)
  else (lon - node.extent.west) * node.extent.inv_x

noncomputable def gridY (node : Node ℝ) (lat : ℝ) : ℝ := (lat - node.extent.south) * node.extent.inv_y

/-- The part of `bilinear_sample` that follows the grid coordinates: a helper, tied to the code by
`bilinear_sample_eq`. -/
private noncomputable def sampleTail (node : Node ℝ) (sample : ℤ) (grid_x grid_y : ℝ) : Except Gen.engine.TransformError ℝ := do
  let extent := node.extent
  let ix := (Gen.projections.gridshift.floor_i32 (α := ℝ)) grid_x
  let iy := (Gen.projections.gridshift.floor_i32 (α := ℝ)) grid_y
  if (((ix < (0 : Int)) ∨ (ix ≥ node.width)) ∨ (iy < (0 : Int))) ∨ (iy ≥ node.height) then
    throw Gen.engine.TransformError.OutsideGrid
  let fx := grid_x - (Num.ofInt ix : ℝ)
  let fy := grid_y - (Num.ofInt iy : ℝ)
  let ix2 := if (ix + (1 : Int)) ≥ node.width then (if (Gen.projections.gridshift.Extent.full_world (α := ℝ) extent) = true then (0 : Int) else (node.width - (1 : Int))) else (ix + (1 : Int))
  let iy2 := if (iy + (1 : Int)) ≥ node.height then (node.height - (1 : Int)) else (iy + (1 : Int))
  let read := fun x y => Rs.okOr (Gen.projections.gridshift.Node.value (α := ℝ) node sample x y) Gen.engine.TransformError.OutsideGrid
  let t'1 ← read ix iy
  let a := t'1
  let t'2 ← read ix2 iy
  let b := t'2
  let t'3 ← read ix iy2
  let c := t'3
  let t'4 ← read ix2 iy2
  let d := t'4
  let valid := fun (value : ℝ) => !(Gen.projections.gridshift.Node.nodata_value (α := ℝ) node value)
  let corners := #[(a, valid a), (b, valid b), (c, valid c), (d, valid d)]
  let count := Int.ofNat (corners.filter (fun ((_, ok) : (ℝ × Bool)) => ok)).size
  if count = (0 : Int) then
    throw Gen.engine.TransformError.OutsideGrid
  let xy := fx * fy
  let weights := #[(((1.0 : ℝ) - fx) - fy) + xy, fx - xy, fy - xy, xy]
  let values := #[a, b, c, d]
  if count = (4 : Int) then
    let mut sum := (0.0 : ℝ)
    for index in Rs.rangeI (0 : Int) (4 : Int) do
      sum := sum + ((Rs.idx values index) * (Rs.idx weights index))
    return sum
  let mut sum := (0.0 : ℝ)
  let mut weight := (0.0 : ℝ)
  for index in Rs.rangeI (0 : Int) (4 : Int) do
    if (Rs.idx corners index).2 = true then
      sum := sum + ((Rs.idx values index) * (Rs.idx weights index))
      weight := weight + (Rs.idx weights index)
  if Num.eq weight (0.0 : ℝ) then
    throw Gen.engine.TransformError.OutsideGrid
  return sum / weight

private theorem bilinear_sample_eq (node : Node ℝ) (sample : ℤ) (lon lat : ℝ) (hg : node.extent.geographic = true) :
    bilinear_sample node sample lon lat = sampleTail node sample (gridX node lon) (gridY node lat) := by
  unfold bilinear_sample gridX gridY sampleTail
  rw [if_neg (not_not.mpr hg)]
  by_cases c1 : lon < node.extent.west <;> by_cases c2 : node.extent.east < lon <;>
    by_cases c3 : node.extent.full_world = true <;>
    simp only [num_lt, num_gt, num_sub, num_mul, num_add, tau_real, c1, c2, c3, Bool.false_eq_true, if_true, if_false] <;> rfl

/-- Where a value comes back: the grid is geographic, the cell and its four nodes are in the grid, the value is a
node value or an average of the nodes that hold data, with the bilinear weights. Grid coordinates within `i32`. -/
theorem bilinear_sample_between (node : Node ℝ) (sample : ℤ) (lon lat v : ℝ)
    (bx : -2147483648 ≤ gridX node lon ∧ gridX node lon < 2147483647)
    (by' : -2147483648 ≤ gridY node lat ∧ gridY node lat < 2147483647)
    (h : bilinear_sample node sample lon lat = .ok v) :
    node.extent.geographic = true ∧
    ∃ ix iy ix2 iy2 : ℤ, ∃ a b c d : ℝ,
      (0 ≤ ix ∧ ix < node.width) ∧ (0 ≤ iy ∧ iy < node.height) ∧ (0 ≤ ix2 ∧ ix2 < node.width) ∧ (0 ≤ iy2 ∧ iy2 < node.height) ∧
      (ix : ℝ) ≤ gridX node lon ∧ gridX node lon < ix + 1 ∧ (iy : ℝ) ≤ gridY node lat ∧ gridY node lat < iy + 1 ∧
      node.value sample ix iy = some a ∧ node.value sample ix2 iy = some b ∧
      node.value sample ix iy2 = some c ∧ node.value sample ix2 iy2 = some d ∧
      (∀ lo hi : ℝ, (node.nodata_value a = false → lo ≤ a ∧ a ≤ hi) → (node.nodata_value b = false → lo ≤ b ∧ b ≤ hi) →
        (node.nodata_value c = false → lo ≤ c ∧ c ≤ hi) → (node.nodata_value d = false → lo ≤ d ∧ d ≤ hi) → lo ≤ v ∧ v ≤ hi) ∧
      (node.nodata_value a = false → node.nodata_value b = false → node.nodata_value c = false → node.nodata_value d = false →
        v = bilinear (gridX node lon - ix) (gridY node lat - iy) a b c d) := by
  by_cases hg : node.extent.geographic = true
  swap
  · unfold bilinear_sample at h
    rw [if_pos hg] at h; cases h
  refine ⟨hg, ?_⟩
  rw [bilinear_sample_eq node sample lon lat hg] at h
  generalize hgx : gridX node lon = X at h bx ⊢
  generalize hgy : gridY node lat = Y at h by' ⊢
  unfold sampleTail at h
  simp only [except_pure, except_throw, num_ofInt, num_sub, num_mul, num_add, num_lt, num_gt] at h
  rw [floor_i32_range _ bx.1 bx.2, floor_i32_range _ by'.1 by'.2] at h
  generalize hix : ⌊X⌋ = ix at h
  generalize hiy : ⌊Y⌋ = iy at h
  by_cases hr : ((ix < 0 ∨ ix ≥ node.width) ∨ iy < 0) ∨ iy ≥ node.height
  · rw [if_pos hr] at h; cases h
  rw [if_neg hr] at h
  push Not at hr
  obtain ⟨⟨⟨x0, x1⟩, y0⟩, y1⟩ := hr
  generalize hix2 : (if ix + 1 ≥ node.width then (if node.extent.full_world = true then (0 : ℤ) else node.width - 1) else ix + 1) = ix2 at h
  generalize hiy2 : (if iy + 1 ≥ node.height then node.height - 1 else iy + 1) = iy2 at h
  have bx2 : 0 ≤ ix2 ∧ ix2 < node.width := by rw [← hix2]; split_ifs <;> omega
  have by2 : 0 ≤ iy2 ∧ iy2 < node.height := by rw [← hiy2]; split_ifs <;> omega
  cases ha : node.value sample ix iy with
  | none => rw [ha] at h; cases h
  | some a =>
  rw [ha] at h
  simp only [Rs.okOr, except_bind_ok] at h
  cases hb : node.value sample ix2 iy with
  | none => rw [hb] at h; cases h
  | some b =>
  rw [hb] at h
  simp only [Rs.okOr, except_bind_ok] at h
  cases hc : node.value sample ix iy2 with
  | none => rw [hc] at h; cases h
  | some c =>
  rw [hc] at h
  simp only [Rs.okOr, except_bind_ok] at h
  cases hd : node.value sample ix2 iy2 with
  | none => rw [hd] at h; cases h
  | some d =>
  rw [hd] at h
  simp only [Rs.okOr, except_bind_ok] at h
  have fx0 : (ix : ℝ) ≤ X := hix ▸ Int.floor_le X
  have fx1 : X < ix + 1 := hix ▸ Int.lt_floor_add_one X
  have fy0 : (iy : ℝ) ≤ Y := hiy ▸ Int.floor_le Y
  have fy1 : Y < iy + 1 := hiy ▸ Int.lt_floor_add_one Y
  refine ⟨ix, iy, ix2, iy2, a, b, c, d, ⟨x0, x1⟩, ⟨y0, y1⟩, bx2, by2, fx0, fx1, fy0, fy1, ha, hb, hc, hd, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, X - (ix : ℝ) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Y - (iy : ℝ) = q := ⟨_, rfl⟩
  have W := cell_weights p q (by linarith) (by linarith) (by linarith) (by linarith)
  have eb : bilinear p q a b c d = a * (1 - p - q + p * q) + b * (p - p * q) + c * (q - p * q) + d * (p * q) := by
    simp only [bilinear, id_run, id_pure, num_add, num_sub, num_mul, one_lit]; ring
  rw [hp, hq] at h ⊢
  rw [eb]
  simp only [one_lit, zero_lit, range4, num_add, num_mul, num_div, num_sub] at h
  obtain ⟨w1, w2, w3, w4⟩ := W
  generalize e1 : 1 - p - q + p * q = k1 at h w1 ⊢
  generalize e2 : p - p * q = k2 at h w2 ⊢
  generalize e3 : q - p * q = k3 at h w3 ⊢
  generalize e4 : p * q = k4 at h w4 ⊢
  have ks : k1 + k2 + k3 + k4 = 1 := by rw [← e1, ← e2, ← e3, ← e4]; ring
  have avg : ∀ (s w lo hi : ℝ), 0 < w → lo * w ≤ s → s ≤ hi * w → s / w = v → lo ≤ v ∧ v ≤ hi := by
    intro s w lo hi hw l u e
    rw [← e]
    exact ⟨(le_div_iff₀ hw).mpr l, (div_le_iff₀ hw).mpr u⟩
  cases va : node.nodata_value a <;> cases vb : node.nodata_value b <;> cases vc : node.nodata_value c <;>
    cases vd : node.nodata_value d <;>
    simp [va, vb, vc, vd, ← Array.forIn_toList, num_eq, except_pure, except_throw, except_bind_ok] at h ⊢
  all_goals try (split_ifs at h with hz)
  all_goals try (cases h; done)
  all_goals try (cases h)
  all_goals (
    try refine ⟨?_, by first | rfl | linarith⟩)
  all_goals (
    intro lo hi
    intros
    try have la := mul_le_mul_of_nonneg_right (‹lo ≤ a›) w1
    try have lb := mul_le_mul_of_nonneg_right (‹lo ≤ b›) w2
    try have lc := mul_le_mul_of_nonneg_right (‹lo ≤ c›) w3
    try have ld := mul_le_mul_of_nonneg_right (‹lo ≤ d›) w4
    try have ua := mul_le_mul_of_nonneg_right (‹a ≤ hi›) w1
    try have ub := mul_le_mul_of_nonneg_right (‹b ≤ hi›) w2
    try have uc := mul_le_mul_of_nonneg_right (‹c ≤ hi›) w3
    try have ud := mul_le_mul_of_nonneg_right (‹d ≤ hi›) w4)
  all_goals first
    | (have e : lo * (k1 + k2 + k3 + k4) = lo := by rw [ks, mul_one]
       have f : hi * (k1 + k2 + k3 + k4) = hi := by rw [ks, mul_one]
       constructor <;> linarith)
    | (refine avg _ _ lo hi (lt_of_le_of_ne (by positivity) (Ne.symm hz)) ?_ ?_ rfl <;> (try simp only [mul_add]) <;> linarith)

end ProjModel.Gen.projections.gridshift
