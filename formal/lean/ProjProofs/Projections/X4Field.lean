import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.gridshift.s06

/-! # The field that a shift grid gives: one sheet, without a jump from cell to cell -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Field

open Gen.projections.gridshift LotC

/-! ## The sheet through the nodes -/

/-- The broken line through the values `v`, one at each whole number. -/
noncomputable def x4_line (v : ℤ → ℝ) (X : ℝ) : ℝ := (1 - Int.fract X) * v ⌊X⌋ + Int.fract X * v (⌊X⌋ + 1)

/-- The sheet through the values `v` of the nodes of a grid: a broken line along each axis. -/
noncomputable def x4_sheet (v : ℤ → ℤ → ℝ) (X Y : ℝ) : ℝ := x4_line (fun j => x4_line (fun i => v i j) X) Y

theorem x4_sheet_rows (v : ℤ → ℤ → ℝ) (X Y : ℝ) :
    x4_sheet v X Y = (1 - Int.fract Y) * x4_line (fun i => v i ⌊Y⌋) X + Int.fract Y * x4_line (fun i => v i (⌊Y⌋ + 1)) X := rfl

theorem x4_line_steps (v : ℤ → ℝ) (L : ℝ) (h : ∀ i, |v (i + 1) - v i| ≤ L) (i : ℤ) (n : ℕ) : |v (i + n) - v i| ≤ L * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := h (i + n)
    rw [abs_le] at a ih ⊢
    push_cast
    rw [← add_assoc]
    constructor <;> nlinarith [a.1, a.2, ih.1, ih.2]

/-- The broken line goes up or down no faster than from one value to the next. -/
theorem x4_line_lip (v : ℤ → ℝ) (L : ℝ) (h : ∀ i, |v (i + 1) - v i| ≤ L) (X X' : ℝ) : |x4_line v X - x4_line v X'| ≤ L * |X - X'| := by
  have L0 : 0 ≤ L := le_trans (abs_nonneg _) (h 0)
  have le : ∀ X X' : ℝ, X ≤ X' → |x4_line v X - x4_line v X'| ≤ L * (X' - X) := by
    intro X X' hx
    have f0 := Int.fract_nonneg X
    have f1 := (Int.fract_lt_one X).le
    have g0 := Int.fract_nonneg X'
    have g1 := (Int.fract_lt_one X').le
    have e : (⌊X⌋ : ℝ) + Int.fract X = X := Int.floor_add_fract X
    have e' : (⌊X'⌋ : ℝ) + Int.fract X' = X' := Int.floor_add_fract X'
    have d := h ⌊X⌋
    have d' := h ⌊X'⌋
    have m := Int.floor_mono hx
    unfold x4_line
    generalize Int.fract X = f at *
    generalize Int.fract X' = g at *
    rcases eq_or_lt_of_le m with c | c
    · rw [← c] at e' ⊢
      have k : (1 - f) * v ⌊X⌋ + f * v (⌊X⌋ + 1) - ((1 - g) * v ⌊X⌋ + g * v (⌊X⌋ + 1)) = (f - g) * (v (⌊X⌋ + 1) - v ⌊X⌋) := by ring
      rw [k, abs_mul, show X' - X = g - f by linarith, abs_of_nonpos (by linarith : f - g ≤ 0), show -(f - g) = g - f by ring, mul_comm]
      exact mul_le_mul_of_nonneg_right d (by linarith)
    · obtain ⟨n, hn⟩ := Int.le.dest (show ⌊X⌋ + 1 ≤ ⌊X'⌋ by omega)
      have s := x4_line_steps v L h (⌊X⌋ + 1) n
      rw [hn] at s
      have cn : (⌊X⌋ : ℝ) + 1 + n = ⌊X'⌋ := by exact_mod_cast hn
      have k : (1 - f) * v ⌊X⌋ + f * v (⌊X⌋ + 1) - ((1 - g) * v ⌊X'⌋ + g * v (⌊X'⌋ + 1)) =
          -((1 - f) * (v (⌊X⌋ + 1) - v ⌊X⌋)) - (v ⌊X'⌋ - v (⌊X⌋ + 1)) - g * (v (⌊X'⌋ + 1) - v ⌊X'⌋) := by ring
      rw [k]
      have a1 : |(1 - f) * (v (⌊X⌋ + 1) - v ⌊X⌋)| ≤ (1 - f) * L := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - f)]; exact mul_le_mul_of_nonneg_left d (by linarith)
      have a2 : |g * (v (⌊X'⌋ + 1) - v ⌊X'⌋)| ≤ g * L := by rw [abs_mul, abs_of_nonneg g0]; exact mul_le_mul_of_nonneg_left d' g0
      have t : X' - X = (1 - f) + n + g := by linarith
      rw [t]
      rw [abs_le] at a1 a2 s ⊢
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, s.1, s.2]
  rcases le_total X X' with c | c
  · rw [abs_of_nonpos (by linarith : X - X' ≤ 0), show -(X - X') = X' - X by ring]; exact le X X' c
  · rw [abs_of_nonneg (by linarith : 0 ≤ X - X'), abs_sub_comm]; exact le X' X c

/-- A mean of two numbers no greater than `B` is no greater than `B`. -/
theorem x4_mean (f a b B : ℝ) (f0 : 0 ≤ f) (f1 : f ≤ 1) (ha : |a| ≤ B) (hb : |b| ≤ B) : |(1 - f) * a + f * b| ≤ B := by
  rw [abs_le] at *
  constructor <;> nlinarith [mul_nonneg f0 (sub_nonneg.mpr hb.2), mul_nonneg f0 (by linarith [hb.1] : 0 ≤ B + b), mul_nonneg (sub_nonneg.mpr f1) (sub_nonneg.mpr ha.2),
    mul_nonneg (sub_nonneg.mpr f1) (by linarith [ha.1] : 0 ≤ B + a)]

theorem x4_sheet_lip (v : ℤ → ℤ → ℝ) (Lx Ly : ℝ) (hx : ∀ i j, |v (i + 1) j - v i j| ≤ Lx) (hy : ∀ i j, |v i (j + 1) - v i j| ≤ Ly) (X Y X' Y' : ℝ) :
    |x4_sheet v X Y - x4_sheet v X' Y'| ≤ Lx * |X - X'| + Ly * |Y - Y'| := by
  have a : |x4_sheet v X Y - x4_sheet v X' Y| ≤ Lx * |X - X'| := by
    rw [x4_sheet_rows, x4_sheet_rows]
    have := x4_mean (Int.fract Y) (x4_line (fun i => v i ⌊Y⌋) X - x4_line (fun i => v i ⌊Y⌋) X') (x4_line (fun i => v i (⌊Y⌋ + 1)) X - x4_line (fun i => v i (⌊Y⌋ + 1)) X') _
      (Int.fract_nonneg Y) (Int.fract_lt_one Y).le (x4_line_lip _ Lx (fun i => hx i _) X X') (x4_line_lip _ Lx (fun i => hx i _) X X')
    refine le_of_eq_of_le (congrArg abs ?_) this
    ring
  have b : |x4_sheet v X' Y - x4_sheet v X' Y'| ≤ Ly * |Y - Y'| := by
    refine x4_line_lip _ Ly (fun j => ?_) Y Y'
    have := x4_mean (Int.fract X') (v ⌊X'⌋ (j + 1) - v ⌊X'⌋ j) (v (⌊X'⌋ + 1) (j + 1) - v (⌊X'⌋ + 1) j) Ly (Int.fract_nonneg X') (Int.fract_lt_one X').le (hy _ _) (hy _ _)
    refine le_of_eq_of_le (congrArg abs ?_) this
    simp only [x4_line]; ring
  calc |x4_sheet v X Y - x4_sheet v X' Y'| = |(x4_sheet v X Y - x4_sheet v X' Y) + (x4_sheet v X' Y - x4_sheet v X' Y')| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add a b)

theorem x4_line_node (v : ℤ → ℝ) (i : ℤ) : x4_line v i = v i := by simp [x4_line]

theorem x4_sheet_node (v : ℤ → ℤ → ℝ) (i j : ℤ) : x4_sheet v i j = v i j := by unfold x4_sheet; rw [x4_line_node, x4_line_node]

theorem x4_sheet_turn (v : ℤ → ℤ → ℝ) (w : ℤ) (hv : ∀ i j, v (i + w) j = v i j) (X Y : ℝ) (k : ℤ) : x4_sheet v (X + w * k) Y = x4_sheet v X Y := by
  have hk : ∀ (k i j : ℤ), v (i + w * k) j = v i j := by
    intro k
    induction k using Int.induction_on with
    | zero => intro i j; simp
    | succ k ih => intro i j; rw [show i + w * ((k : ℤ) + 1) = (i + w * k) + w by ring, hv, ih]
    | pred k ih => intro i j; rw [← hv, show i + w * (-(k : ℤ) - 1) + w = i + w * (-(k : ℤ)) by ring, ih]
  have e : X + (w : ℝ) * k = X + ((w * k : ℤ) : ℝ) := by push_cast; ring
  have a : ∀ j, x4_line (fun i => v i j) (X + w * k) = x4_line (fun i => v i j) X := by
    intro j
    rw [e, x4_line, x4_line, Int.floor_add_intCast, Int.fract_add_intCast, show ⌊X⌋ + w * k + 1 = (⌊X⌋ + 1) + w * k by ring, hk, hk]
  unfold x4_sheet
  simp only [a]

/-! ## The code reads that sheet -/

/-- `floor_i32` is the floor on the whole `i32` range, negative values included. -/
theorem x4_floor (v : ℝ) (h0 : -2147483648 ≤ v) (h1 : v < 2147483647) : floor_i32 v = ⌊v⌋ := by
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

/-- `wrap_mod` is the remainder in `[0, width)`, by a whole number of widths. -/
theorem x4_wrap (v w : ℝ) (hw : 0 < w) : 0 ≤ wrap_mod v w ∧ wrap_mod v w < w ∧ ∃ k : ℤ, wrap_mod v w = v + w * k := by
  obtain ⟨⟨k1, e1⟩, b1, -⟩ := rem_spec (v + w) w hw
  obtain ⟨⟨k2, e2⟩, b2, p2, -⟩ := rem_spec (Num.rem (v + w) w + w) w hw
  have e : wrap_mod v w = Num.rem (Num.rem (v + w) w + w) w := rfl
  rw [e]
  refine ⟨p2 (by linarith [(abs_lt.mp b1).1]), (abs_lt.mp b2).2, 2 - k1 - k2, ?_⟩
  rw [e2, e1]; push_cast; ring

/-- The column the code reads at, before the floor: the longitude moved by a turn, or wrapped on a whole-world grid. -/
noncomputable def x4_gridX (node : Node ℝ) (lon : ℝ) : ℝ :=
  if lon < node.extent.west then
    (if node.extent.full_world = true then wrap_mod ((lon - node.extent.west) * node.extent.inv_x) node.width
     else (lon + 2 * Real.pi - node.extent.west) * node.extent.inv_x)
  else if node.extent.east < lon then
    (if node.extent.full_world = true then wrap_mod ((lon - node.extent.west) * node.extent.inv_x) node.width
     else (lon - 2 * Real.pi - node.extent.west) * node.extent.inv_x)
  else (lon - node.extent.west) * node.extent.inv_x

noncomputable def x4_gridY (node : Node ℝ) (lat : ℝ) : ℝ := (lat - node.extent.south) * node.extent.inv_y

/-- The part of `bilinear_sample` that follows the grid coordinates: a helper, tied to the code by
`x4_sample_tail`. -/
noncomputable def x4_tail (node : Node ℝ) (sample : ℤ) (grid_x grid_y : ℝ) : Except Gen.engine.TransformError ℝ := do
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

theorem x4_sample_tail (node : Node ℝ) (sample : ℤ) (lon lat : ℝ) (hg : node.extent.geographic = true) :
    bilinear_sample node sample lon lat = x4_tail node sample (x4_gridX node lon) (x4_gridY node lat) := by
  unfold bilinear_sample x4_gridX x4_gridY x4_tail
  rw [if_neg (not_not.mpr hg)]
  by_cases c1 : lon < node.extent.west <;> by_cases c2 : node.extent.east < lon <;>
    by_cases c3 : node.extent.full_world = true <;>
    simp only [num_lt, num_gt, num_sub, num_mul, num_add, tau_real, c1, c2, c3, Bool.false_eq_true, if_true, if_false] <;> rfl


/-- The column of the grid at the whole number `i`: the grid goes on around the world, or its last column stands for all that follow. -/
noncomputable def x4_col (node : Node ℝ) (i : ℤ) : ℤ := if node.extent.full_world = true then i % node.width else max 0 (min i (node.width - 1))

noncomputable def x4_row (node : Node ℝ) (j : ℤ) : ℤ := max 0 (min j (node.height - 1))

theorem x4_tail_sheet (node : Node ℝ) (sample : ℤ) (V : ℤ → ℤ → ℝ) (X Y : ℝ) (hw : node.width ≤ 2147483647) (hh : node.height ≤ 2147483647)
    (nodes : ∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → node.value sample i j = some (V i j) ∧ node.nodata_value (V i j) = false)
    (X0 : 0 ≤ X) (X1 : X < node.width) (Y0 : 0 ≤ Y) (Y1 : Y < node.height) :
    x4_tail node sample X Y = .ok (x4_sheet (fun i j => V (x4_col node i) (x4_row node j)) X Y) := by
  have wR : (node.width : ℝ) ≤ 2147483647 := by exact_mod_cast hw
  have hR : (node.height : ℝ) ≤ 2147483647 := by exact_mod_cast hh
  have i0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
  have j0 : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.mpr Y0
  have i1 : ⌊X⌋ < node.width := Int.floor_lt.mpr X1
  have j1 : ⌊Y⌋ < node.height := Int.floor_lt.mpr Y1
  have c1 : x4_col node ⌊X⌋ = ⌊X⌋ := by unfold x4_col; split_ifs; exact Int.emod_eq_of_lt i0 i1; omega
  have r1 : x4_row node ⌊Y⌋ = ⌊Y⌋ := by unfold x4_row; omega
  have c2 : (if ⌊X⌋ + 1 ≥ node.width then (if node.extent.full_world = true then (0 : ℤ) else node.width - 1) else ⌊X⌋ + 1) = x4_col node (⌊X⌋ + 1) := by
    unfold x4_col
    split_ifs with a b b
    · rw [show ⌊X⌋ + 1 = node.width by omega, Int.emod_self]
    · omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · omega
  have r2 : (if ⌊Y⌋ + 1 ≥ node.height then node.height - 1 else ⌊Y⌋ + 1) = x4_row node (⌊Y⌋ + 1) := by unfold x4_row; split_ifs <;> omega
  have c3 : 0 ≤ x4_col node (⌊X⌋ + 1) ∧ x4_col node (⌊X⌋ + 1) < node.width := by rw [← c2]; split_ifs <;> omega
  have r3 : 0 ≤ x4_row node (⌊Y⌋ + 1) ∧ x4_row node (⌊Y⌋ + 1) < node.height := by rw [← r2]; split_ifs <;> omega
  unfold x4_tail
  simp only [except_pure, except_throw, num_ofInt, num_sub, num_mul, num_add, num_lt, num_gt]
  rw [x4_floor _ (by linarith) (by linarith), x4_floor _ (by linarith) (by linarith), if_neg (by omega), c2, r2]
  obtain ⟨n1, v1⟩ := nodes ⌊X⌋ ⌊Y⌋ i0 i1 j0 j1
  obtain ⟨n2, v2⟩ := nodes _ ⌊Y⌋ c3.1 c3.2 j0 j1
  obtain ⟨n3, v3⟩ := nodes ⌊X⌋ _ i0 i1 r3.1 r3.2
  obtain ⟨n4, v4⟩ := nodes _ _ c3.1 c3.2 r3.1 r3.2
  simp only [n1, n2, n3, n4, Rs.okOr, except_bind_ok, v1, v2, v3, v4]
  simp [← Array.forIn_toList, range4, except_bind_ok, one_lit, zero_lit, x4_sheet, x4_line, c1, r1, ← Int.self_sub_floor]
  ring

/-- The shift at a longitude and a latitude: the sheet through the nodes of the grid, laid over the whole plane. -/
noncomputable def x4_field (node : Node ℝ) (V : ℤ → ℤ → ℝ) (lon lat : ℝ) : ℝ :=
  x4_sheet (fun i j => V (x4_col node i) (x4_row node j)) ((lon - node.extent.west) * node.extent.inv_x) ((lat - node.extent.south) * node.extent.inv_y)

/-- A geographic grid whose nodes all hold data, with the values `V`, and whose edges are at its first and last nodes. -/
structure X4Full (node : Node ℝ) (sample : ℤ) (V : ℤ → ℤ → ℝ) : Prop where
  geo : node.extent.geographic = true
  wide : 0 < node.width ∧ node.width ≤ 2147483647
  high : 0 < node.height ∧ node.height ≤ 2147483647
  stepx : 0 < node.extent.inv_x
  stepy : 0 < node.extent.inv_y
  east : (node.extent.east - node.extent.west) * node.extent.inv_x = node.width - 1
  north : (node.extent.north - node.extent.south) * node.extent.inv_y = node.height - 1
  data : ∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → node.value sample i j = some (V i j) ∧ node.nodata_value (V i j) = false

/-- On its whole rectangle, edges included, `bilinear_sample` is one field: the sheet through the nodes. On a grid that goes
around the world it is so at every longitude, however many turns away. -/
theorem x4_sample_field (node : Node ℝ) (sample : ℤ) (V : ℤ → ℤ → ℝ) (full : X4Full node sample V) (lon lat : ℝ)
    (hx : (node.extent.west ≤ lon ∧ lon ≤ node.extent.east) ∨ node.extent.full_world = true) (hy : node.extent.south ≤ lat ∧ lat ≤ node.extent.north) :
    bilinear_sample node sample lon lat = .ok (x4_field node V lon lat) := by
  obtain ⟨geo, wide, high, stepx, stepy, east, north, data⟩ := full
  have y0 : 0 ≤ x4_gridY node lat := mul_nonneg (by linarith [hy.1]) stepy.le
  have y1 : x4_gridY node lat < node.height := by
    have : x4_gridY node lat ≤ (node.extent.north - node.extent.south) * node.extent.inv_y := mul_le_mul_of_nonneg_right (by linarith [hy.2]) stepy.le
    linarith
  rw [x4_sample_tail _ _ _ _ geo]
  by_cases c : node.extent.west ≤ lon ∧ lon ≤ node.extent.east
  · have e : x4_gridX node lon = (lon - node.extent.west) * node.extent.inv_x := by
      unfold x4_gridX; rw [if_neg (not_lt.mpr c.1), if_neg (not_lt.mpr c.2)]
    have x1 : (lon - node.extent.west) * node.extent.inv_x ≤ (node.extent.east - node.extent.west) * node.extent.inv_x := mul_le_mul_of_nonneg_right (by linarith [c.2]) stepx.le
    rw [e]
    exact x4_tail_sheet node sample V _ _ wide.2 high.2 data (mul_nonneg (by linarith [c.1]) stepx.le) (by linarith) y0 y1
  · have fw := hx.resolve_left c
    have e : x4_gridX node lon = wrap_mod ((lon - node.extent.west) * node.extent.inv_x) node.width := by
      unfold x4_gridX
      rw [if_pos fw, if_pos fw]
      by_cases a : lon < node.extent.west
      · rw [if_pos a]
      · rw [if_neg a, if_pos (not_le.mp fun b => c ⟨not_lt.mp a, b⟩)]
    obtain ⟨a0, a1, k, hk⟩ := x4_wrap ((lon - node.extent.west) * node.extent.inv_x) node.width (by exact_mod_cast wide.1)
    rw [e, x4_tail_sheet node sample V _ _ wide.2 high.2 data a0 a1 y0 y1, hk, x4_sheet_turn _ node.width]
    · rfl
    · intro i j
      simp only [x4_col, fw, if_true, Int.add_emod_right]

theorem x4_col_step (node : Node ℝ) (i : ℤ) (w : 0 < node.width) :
    (0 ≤ x4_col node i ∧ x4_col node i < node.width) ∧ (x4_col node (i + 1) = x4_col node i ∨ x4_col node (i + 1) = x4_col node i + 1 ∨
      (node.extent.full_world = true ∧ x4_col node i = node.width - 1 ∧ x4_col node (i + 1) = 0)) := by
  unfold x4_col
  split_ifs with h
  · have a := Int.emod_nonneg i (ne_of_gt w)
    have b := Int.emod_lt_of_pos i w
    refine ⟨⟨a, b⟩, ?_⟩
    rw [Int.add_emod]
    rcases eq_or_ne (i % node.width) (node.width - 1) with c | c
    · refine .inr (.inr ⟨h, c, ?_⟩)
      rcases eq_or_ne node.width 1 with d | d
      · rw [d]; exact Int.emod_one _
      · rw [c, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega), show node.width - 1 + 1 = node.width by ring, Int.emod_self]
    · refine .inr (.inl ?_)
      rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  · refine ⟨by omega, ?_⟩
    omega

/-- The shift never jumps: where two neighbouring nodes differ by at most `Lx` along a row (first and last column too when the grid goes
around the world) and `Ly` along a column, two points differ by at most that much for each step of the grid between them. -/
theorem x4_field_lip (node : Node ℝ) (V : ℤ → ℤ → ℝ) (Lx Ly : ℝ) (w : 0 < node.width) (h : 0 < node.height) (sx : 0 ≤ node.extent.inv_x) (sy : 0 ≤ node.extent.inv_y)
    (Lx0 : 0 ≤ Lx) (Ly0 : 0 ≤ Ly) (hx : ∀ i j, 0 ≤ i → i + 1 < node.width → 0 ≤ j → j < node.height → |V (i + 1) j - V i j| ≤ Lx)
    (hs : node.extent.full_world = true → ∀ j, 0 ≤ j → j < node.height → |V 0 j - V (node.width - 1) j| ≤ Lx)
    (hy : ∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j + 1 < node.height → |V i (j + 1) - V i j| ≤ Ly) (lon lat lon' lat' : ℝ) :
    |x4_field node V lon lat - x4_field node V lon' lat'| ≤ Lx * node.extent.inv_x * |lon - lon'| + Ly * node.extent.inv_y * |lat - lat'| := by
  have r : ∀ j, 0 ≤ x4_row node j ∧ x4_row node j < node.height := fun j => by unfold x4_row; omega
  have := x4_sheet_lip (fun i j => V (x4_col node i) (x4_row node j)) Lx Ly (fun i j => ?_) (fun i j => ?_)
    ((lon - node.extent.west) * node.extent.inv_x) ((lat - node.extent.south) * node.extent.inv_y)
    ((lon' - node.extent.west) * node.extent.inv_x) ((lat' - node.extent.south) * node.extent.inv_y)
  · rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg sx, abs_of_nonneg sy, show lon - node.extent.west - (lon' - node.extent.west) = lon - lon' by ring,
      show lat - node.extent.south - (lat' - node.extent.south) = lat - lat' by ring] at this
    unfold x4_field
    linarith
  · obtain ⟨b, c⟩ := x4_col_step node i w
    have b' := (x4_col_step node (i + 1) w).1
    show |V (x4_col node (i + 1)) (x4_row node j) - V (x4_col node i) (x4_row node j)| ≤ Lx
    rcases c with c | c | ⟨f, c, d⟩
    · rw [c, sub_self, abs_zero]; exact Lx0
    · rw [c] at b' ⊢; exact hx _ _ b.1 b'.2 (r j).1 (r j).2
    · rw [c, d]; exact hs f _ (r j).1 (r j).2
  · have b := (x4_col_step node i w).1
    show |V (x4_col node i) (x4_row node (j + 1)) - V (x4_col node i) (x4_row node j)| ≤ Ly
    have : x4_row node (j + 1) = x4_row node j ∨ x4_row node (j + 1) = x4_row node j + 1 := by unfold x4_row; omega
    rcases this with c | c
    · rw [c, sub_self, abs_zero]; exact Ly0
    · have := (r (j + 1)).2; rw [c] at this ⊢; exact hy _ _ b.1 b.2 (r j).1 this

/-- The field is the same a whole turn away, when the columns of the grid divide the turn. -/
theorem x4_field_turn (node : Node ℝ) (V : ℤ → ℤ → ℝ) (fw : node.extent.full_world = true) (e : 2 * Real.pi * node.extent.inv_x = node.width) (lon lat : ℝ) (k : ℤ) :
    x4_field node V (lon + 2 * Real.pi * k) lat = x4_field node V lon lat := by
  unfold x4_field
  rw [show (lon + 2 * Real.pi * k - node.extent.west) * node.extent.inv_x = (lon - node.extent.west) * node.extent.inv_x + (2 * Real.pi * node.extent.inv_x) * k by ring, e,
    x4_sheet_turn _ node.width]
  intro i j
  simp only [x4_col, fw, if_true, Int.add_emod_right]

/-- At a node the field is the value of the node. -/
theorem x4_field_node (node : Node ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) (i0 : 0 ≤ i) (i1 : i < node.width) (j0 : 0 ≤ j) (j1 : j < node.height) (sx : node.extent.inv_x ≠ 0) (sy : node.extent.inv_y ≠ 0) :
    x4_field node V (node.extent.west + i / node.extent.inv_x) (node.extent.south + j / node.extent.inv_y) = V i j := by
  unfold x4_field
  rw [show (node.extent.west + i / node.extent.inv_x - node.extent.west) * node.extent.inv_x = (i : ℝ) by field_simp; ring,
    show (node.extent.south + j / node.extent.inv_y - node.extent.south) * node.extent.inv_y = (j : ℝ) by field_simp; ring, x4_sheet_node]
  have a : x4_col node i = i := by unfold x4_col; split_ifs; exact Int.emod_eq_of_lt i0 i1; omega
  have b : x4_row node j = j := by unfold x4_row; omega
  rw [a, b]

/-! ## A horizontal grid: the same field, and the way back -/

theorem x4_snap (i n : ℤ) (f : ℝ) (h0 : 0 ≤ i) (h1 : i + 1 < n) : snap_index i f n = some (i, f) := by
  simp only [snap_index]
  rw [if_neg (by omega), if_neg (by omega)]

theorem x4_axis (i w : ℤ) (X : ℝ) (i0 : 0 ≤ i) (i1 : i + 1 < w) (hw : w ≤ 2147483647) (lo : (i : ℝ) ≤ X)
    (hi : X ≤ i + 1) :
    ∃ k : ℤ, ∃ f : ℝ, snap_index (floor_i32 X) (X - (floor_i32 X : ℝ)) w = some (k, f) ∧
      ((k = i ∧ f = X - i) ∨ (k = i + 1 ∧ f = 0 ∧ X = i + 1 ∧ i + 2 < w)) := by
  have iR : (0 : ℝ) ≤ i := by exact_mod_cast i0
  have wR : (i : ℝ) + 2 ≤ 2147483647 := by exact_mod_cast (show i + 2 ≤ 2147483647 by omega)
  have X0 : 0 ≤ X := le_trans iR lo
  rcases lt_or_eq_of_le hi with h | h
  · have fl : ⌊X⌋ = i := Int.floor_eq_iff.mpr ⟨lo, h⟩
    rw [x4_floor X (by linarith) (by linarith), fl]
    exact ⟨i, X - i, x4_snap _ _ _ i0 i1, Or.inl ⟨rfl, rfl⟩⟩
  · have fl : ⌊X⌋ = i + 1 := by
      rw [h]
      exact_mod_cast Int.floor_intCast (R := ℝ) (i + 1)
    rw [x4_floor X (by linarith) (by linarith), fl]
    have z : X - ((i + 1 : ℤ) : ℝ) = 0 := by rw [h]; push_cast; ring
    rw [z]
    by_cases c : i + 2 < w
    · exact ⟨i + 1, 0, x4_snap _ _ _ (by omega) (by omega), Or.inr ⟨rfl, rfl, h, c⟩⟩
    · refine ⟨i, 1, ?_, Or.inl ⟨rfl, by rw [h]; ring⟩⟩
      simp only [snap_index, num_gt, num_lt, num_sub, num_mul, REL, zero_lit, one_lit]
      rw [if_neg (by omega), if_pos (by omega), if_pos ⟨by omega, by norm_num⟩, add_sub_cancel_right]


theorem x4_line_closed (v : ℤ → ℝ) (i : ℤ) (X : ℝ) (lo : (i : ℝ) ≤ X) (hi : X ≤ i + 1) : x4_line v X = (1 - (X - i)) * v i + (X - i) * v (i + 1) := by
  rcases lt_or_eq_of_le hi with h | h
  · have fl : ⌊X⌋ = i := Int.floor_eq_iff.mpr ⟨lo, h⟩
    rw [x4_line, ← Int.self_sub_floor, fl]
  · have e : X = ((i + 1 : ℤ) : ℝ) := by rw [h]; push_cast; ring
    rw [e, x4_line_node]; push_cast; ring

/-- The number `i` brought into `0 .. n - 1`. -/
def x4_clamp (n i : ℤ) : ℤ := max 0 (min i (n - 1))

/-- The shift of a horizontal grid at two offsets from its south-west corner, for the nodes `lon` and `lat`. -/
noncomputable def x4_shift (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (g : ℝ × ℝ) : ℝ × ℝ :=
  (x4_sheet (fun i j => lon (x4_clamp node.width i) (x4_clamp node.height j)) (g.1 / node.extent.res_x) (g.2 / node.extent.res_y),
    x4_sheet (fun i j => lat (x4_clamp node.width i) (x4_clamp node.height j)) (g.1 / node.extent.res_x) (g.2 / node.extent.res_y))

/-- On its whole rectangle, edges included, a horizontal grid whose nodes all hold data gives one field: the two sheets through the nodes. -/
theorem x4_h_field (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (g : ℝ × ℝ) (hw : 2 ≤ node.width ∧ node.width ≤ 2147483647) (hh : 2 ≤ node.height ∧ node.height ≤ 2147483647)
    (hx : 0 < node.extent.res_x) (hy : 0 < node.extent.res_y)
    (nodes : ∀ k l : ℤ, 0 ≤ k → k < node.width → 0 ≤ l → l < node.height → h_corner node k l = some (lon k l, lat k l))
    (e0 : 0 ≤ g.1) (e1 : g.1 ≤ (node.width - 1) * node.extent.res_x) (n0 : 0 ≤ g.2) (n1 : g.2 ≤ (node.height - 1) * node.extent.res_y) :
    h_interpolate node g.1 g.2 = some (x4_shift node lon lat g) := by
  have pick : ∀ (w : ℤ) (X : ℝ), 2 ≤ w → 0 ≤ X → X ≤ w - 1 → ∃ i : ℤ, 0 ≤ i ∧ i + 1 < w ∧ (i : ℝ) ≤ X ∧ X ≤ i + 1 := by
    intro w X w2 X0 X1
    have f0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
    by_cases c : ⌊X⌋ + 1 < w
    · exact ⟨⌊X⌋, f0, c, Int.floor_le X, (Int.lt_floor_add_one X).le⟩
    · have a : (w : ℝ) - 1 ≤ ⌊X⌋ := by exact_mod_cast (show w - 1 ≤ ⌊X⌋ by omega)
      have b := Int.floor_le X
      exact ⟨w - 2, by omega, by omega, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨i, i0, i1, il, ih⟩ := pick node.width (g.1 / node.extent.res_x) hw.1 (div_nonneg e0 hx.le) ((div_le_iff₀ hx).mpr e1)
  obtain ⟨j, j0, j1, jl, jh⟩ := pick node.height (g.2 / node.extent.res_y) hh.1 (div_nonneg n0 hy.le) ((div_le_iff₀ hy).mpr n1)
  obtain ⟨kx, fx, sx, cx⟩ := x4_axis i node.width (g.1 / node.extent.res_x) i0 i1 hw.2 il ih
  obtain ⟨ky, fy, sy, cy⟩ := x4_axis j node.height (g.2 / node.extent.res_y) j0 j1 hh.2 jl jh
  have k0 : 0 ≤ kx := by omega
  have k1 : kx + 1 < node.width := by omega
  have l0 : 0 ≤ ky := by omega
  have l1 : ky + 1 < node.height := by omega
  have cl : ∀ n k : ℤ, 0 ≤ k → k < n → x4_clamp n k = k := fun n k a b => by unfold x4_clamp; omega
  have same : ∀ v : ℤ → ℤ → ℝ, x4_sheet (fun i j => v (x4_clamp node.width i) (x4_clamp node.height j)) (g.1 / node.extent.res_x) (g.2 / node.extent.res_y) =
      (1 - fx) * (1 - fy) * v kx ky + fx * (1 - fy) * v (kx + 1) ky + (1 - fx) * fy * v kx (ky + 1) + fx * fy * v (kx + 1) (ky + 1) := by
    intro v
    have bx : (kx : ℝ) ≤ g.1 / node.extent.res_x ∧ g.1 / node.extent.res_x ≤ kx + 1 ∧ fx = g.1 / node.extent.res_x - kx := by
      rcases cx with ⟨a, b⟩ | ⟨a, b, c, d⟩
      · rw [a]; exact ⟨il, ih, b⟩
      · rw [a, b, c]; push_cast; exact ⟨le_refl _, by linarith, by ring⟩
    have by' : (ky : ℝ) ≤ g.2 / node.extent.res_y ∧ g.2 / node.extent.res_y ≤ ky + 1 ∧ fy = g.2 / node.extent.res_y - ky := by
      rcases cy with ⟨a, b⟩ | ⟨a, b, c, d⟩
      · rw [a]; exact ⟨jl, jh, b⟩
      · rw [a, b, c]; push_cast; exact ⟨le_refl _, by linarith, by ring⟩
    unfold x4_sheet
    rw [x4_line_closed _ ky _ by'.1 by'.2.1]
    simp only [x4_line_closed _ kx _ bx.1 bx.2.1, cl node.width kx k0 (by omega), cl node.width (kx + 1) (by omega) k1, cl node.height ky l0 (by omega), cl node.height (ky + 1) (by omega) l1, ← bx.2.2, ← by'.2.2]
    ring
  unfold h_interpolate x4_shift
  rw [same lon, same lat]
  simp only [num_div, num_ofInt, num_sub, sx, sy, Option.bind_eq_bind, Option.bind_some,
    nodes kx ky k0 (by omega) l0 (by omega), nodes (kx + 1) ky (by omega) k1 l0 (by omega),
    nodes kx (ky + 1) k0 (by omega) (by omega) l1, nodes (kx + 1) (ky + 1) (by omega) k1 (by omega) l1,
    num_add, num_mul, one_lit, Option.some.injEq, Prod.mk.injEq]

theorem x4_sheet_bound (v : ℤ → ℤ → ℝ) (A : ℝ) (h : ∀ i j, |v i j| ≤ A) (X Y : ℝ) : |x4_sheet v X Y| ≤ A := by
  have l : ∀ (u : ℤ → ℝ) (X : ℝ), (∀ i, |u i| ≤ A) → |x4_line u X| ≤ A := fun u X hu =>
    x4_mean _ _ _ A (Int.fract_nonneg X) (Int.fract_lt_one X).le (hu _) (hu _)
  exact l _ Y fun j => l _ X fun i => h i j

/-- The sum of the absolute values of the two components. -/
noncomputable def x4_len (x y : ℝ × ℝ) : ℝ := |x.1 - y.1| + |x.2 - y.2|

theorem x4_loop {ε β : Type} (s : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (T : ℝ × ℝ) (L A : ℝ) (L0 : 0 ≤ L)
    (hD : ∀ g ∈ D, (T.1 - (s g).1, T.2 - (s g).2) ∈ D)
    (hL : ∀ g ∈ D, ∀ g' ∈ D, x4_len (s g) (s g') ≤ L * x4_len g g') (small : L ^ 9 * A ≤ 1e-12)
    (mk : ℝ × ℝ → ℤ → β) (f : ℕ → β → Except ε (ForInStep β))
    (hf : ∀ a (g : ℝ × ℝ) (m : ℤ), g ∈ D → 0 < m → f a (mk g m) =
      if (g.1 + (s g).1 - T.1) * (g.1 + (s g).1 - T.1) + (g.2 + (s g).2 - T.2) * (g.2 + (s g).2 - T.2) ≤ 1e-12 * 1e-12
      then .ok (.done (mk (T.1 - (s g).1, T.2 - (s g).2) (m - 1)))
      else .ok (.yield (mk (T.1 - (s g).1, T.2 - (s g).2) (m - 1)))) :
    ∀ (k : ℕ) (l : List ℕ) (g : ℝ × ℝ), k < 9 → k < l.length → g ∈ D →
      x4_len (g.1 + (s g).1, g.2 + (s g).2) T ≤ L ^ (9 - k) * A →
      ∃ g₀ ∈ D, ∃ m : ℤ, 0 < m ∧ |g₀.1 + (s g₀).1 - T.1| ≤ 1e-12 ∧ |g₀.2 + (s g₀).2 - T.2| ≤ 1e-12 ∧
        forIn l (mk g ((k : ℤ) + 2)) f = .ok (mk (T.1 - (s g₀).1, T.2 - (s g₀).2) m) := by
  intro k
  induction k with
  | zero =>
    intro l g _ hl hg hb
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_length_pos hl
    have hb' : x4_len (g.1 + (s g).1, g.2 + (s g).2) T ≤ 1e-12 := le_trans hb small
    unfold x4_len at hb'
    dsimp only at hb'
    have h1 : |g.1 + (s g).1 - T.1| ≤ 1e-12 := by linarith [abs_nonneg (g.2 + (s g).2 - T.2)]
    have h2 : |g.2 + (s g).2 - T.2| ≤ 1e-12 := by linarith [abs_nonneg (g.1 + (s g).1 - T.1)]
    have sq : (g.1 + (s g).1 - T.1) * (g.1 + (s g).1 - T.1) + (g.2 + (s g).2 - T.2) * (g.2 + (s g).2 - T.2)
        ≤ 1e-12 * 1e-12 := by
      have p : |g.1 + (s g).1 - T.1| + |g.2 + (s g).2 - T.2| ≤ 1e-12 := hb'
      have q := mul_le_mul p p (by positivity) (by norm_num : (0 : ℝ) ≤ 1e-12)
      have a1 := abs_mul_abs_self (g.1 + (s g).1 - T.1)
      have a2 := abs_mul_abs_self (g.2 + (s g).2 - T.2)
      nlinarith [mul_nonneg (abs_nonneg (g.1 + (s g).1 - T.1)) (abs_nonneg (g.2 + (s g).2 - T.2))]
    refine ⟨g, hg, 1, by norm_num, h1, h2, ?_⟩
    rw [List.forIn_cons, hf a g _ hg (by norm_num), if_pos sq]
    rfl
  | succ k ih =>
    intro l g hk hl hg hb
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
    have hm : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) + 2 := by positivity
    rw [List.forIn_cons, hf a g _ hg hm]
    split_ifs with near
    · refine ⟨g, hg, ((k + 1 : ℕ) : ℤ) + 2 - 1, by omega, ?_, ?_, rfl⟩
      · exact abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg (g.2 + (s g).2 - T.2)]) (by norm_num)
      · exact abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg (g.1 + (s g).1 - T.1)]) (by norm_num)
    · have eq : ((k + 1 : ℕ) : ℤ) + 2 - 1 = (k : ℤ) + 2 := by push_cast; ring
      have hg' := hD g hg
      have step := hL _ hg' g hg
      have e1 : x4_len (T.1 - (s g).1, T.2 - (s g).2) g = x4_len (g.1 + (s g).1, g.2 + (s g).2) T := by
        simp only [x4_len]
        rw [abs_sub_comm (g.1 + (s g).1), abs_sub_comm (g.2 + (s g).2)]
        congr 2 <;> ring
      have e2 : x4_len ((T.1 - (s g).1) + (s (T.1 - (s g).1, T.2 - (s g).2)).1,
          (T.2 - (s g).2) + (s (T.1 - (s g).1, T.2 - (s g).2)).2) T
          = x4_len (s (T.1 - (s g).1, T.2 - (s g).2)) (s g) := by
        simp only [x4_len]
        congr 2 <;> ring
      have hb' : x4_len ((T.1 - (s g).1) + (s (T.1 - (s g).1, T.2 - (s g).2)).1,
          (T.2 - (s g).2) + (s (T.1 - (s g).1, T.2 - (s g).2)).2) T ≤ L ^ (9 - k) * A := by
        rw [e2]
        refine le_trans step ?_
        rw [e1]
        have : 9 - k = (9 - (k + 1)) + 1 := by omega
        rw [this, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hb L0
      obtain ⟨g₀, h₀, m, mp, r1, r2, run⟩ := ih l' _ (by omega) (by simp at hl; omega) hg' hb'
      refine ⟨g₀, h₀, m, mp, r1, r2, ?_⟩
      simp only [eq, bind, Except.bind]
      exact run

theorem x4_converges (self : Horizontal ℝ) (sets : Array (GridSet ℝ)) (c c' : Gen.engine.Coord ℝ)
    (set : GridSet ℝ) (id : ℤ) (T a : ℝ × ℝ) (s : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (L : ℝ) (L0 : 0 ≤ L)
    (hn : sets.all (fun s => s.null) = false) (he : sets.isEmpty = false)
    (hc : enter self.prepare .Inverse c = .ok c') (hf : find_horizontal sets c'.x c'.y = some (.At set id))
    (hz : h_normalize (Rs.idx set.nodes id).extent c'.x c'.y = T)
    (hs : ∀ g ∈ D, h_interpolate (Rs.idx set.nodes id) g.1 g.2 = some (s g))
    (hT : T ∈ D) (ha : s T = a) (hD : ∀ g ∈ D, (T.1 - (s g).1, T.2 - (s g).2) ∈ D)
    (h0 : (T.1 - a.1, T.2 - a.2) ∈ D)
    (hL : ∀ g ∈ D, ∀ g' ∈ D, x4_len (s g) (s g') ≤ L * x4_len g g')
    (small : L ^ 9 * (|a.1| + |a.2|) ≤ 1e-12) :
    ∃ g ∈ D, self.apply sets c .Inverse = .ok (⟨Gen.angle.adjlon (g.1 + (Rs.idx set.nodes id).extent.west),
        g.2 + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : Gen.engine.Coord ℝ) ∧
      x4_len (g.1 + (s g).1, g.2 + (s g).2) T ≤ 2e-12 * L := by
  unfold Horizontal.apply
  dsimp only
  rw [if_neg (by simp [hn]), hc]
  simp only [except_bind_ok, he, Bool.false_eq_true, if_false, hf, not_true, hz]
  have hsT : h_interpolate (Rs.idx set.nodes id) T.1 T.2 = some (a.1, a.2) := by rw [hs T hT, ha]
  rw [hsT]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have first : x4_len ((T.1 - a.1) + (s (T.1 - a.1, T.2 - a.2)).1, (T.2 - a.2) + (s (T.1 - a.1, T.2 - a.2)).2) T
      ≤ L ^ (9 - 8) * (|a.1| + |a.2|) := by
    have e2 : x4_len ((T.1 - a.1) + (s (T.1 - a.1, T.2 - a.2)).1, (T.2 - a.2) + (s (T.1 - a.1, T.2 - a.2)).2) T
        = x4_len (s (T.1 - a.1, T.2 - a.2)) (s T) := by
      simp only [x4_len, ha]
      congr 2 <;> ring
    have e3 : x4_len (T.1 - a.1, T.2 - a.2) T = |a.1| + |a.2| := by
      simp only [x4_len]
      rw [← abs_neg a.1, ← abs_neg a.2]
      congr 2 <;> ring
    rw [e2]
    simpa [e3] using hL _ h0 T hT
  have key : ∀ (f : ℕ → GridSet ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℤ →
        Except Gen.engine.TransformError (ForInStep (GridSet ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℤ)))
      (K : GridSet ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℤ → Except Gen.engine.TransformError (Gen.engine.Coord ℝ)),
      (∀ i (g : ℝ × ℝ) (m : ℤ), g ∈ D → 0 < m → f i (set, id, T.1, T.2, g.1, g.2, m) =
        if (g.1 + (s g).1 - T.1) * (g.1 + (s g).1 - T.1) + (g.2 + (s g).2 - T.2) * (g.2 + (s g).2 - T.2)
            ≤ 1e-12 * 1e-12
        then .ok (.done (set, id, T.1, T.2, T.1 - (s g).1, T.2 - (s g).2, m - 1))
        else .ok (.yield (set, id, T.1, T.2, T.1 - (s g).1, T.2 - (s g).2, m - 1))) →
      (∀ g : ℝ × ℝ, ∀ m : ℤ, 0 < m → K (set, id, T.1, T.2, g.1, g.2, m) =
        .ok (⟨Gen.angle.adjlon (g.1 + (Rs.idx set.nodes id).extent.west),
          g.2 + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : Gen.engine.Coord ℝ)) →
      ∃ g ∈ D, (forIn (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step)
            (set, id, T.1, T.2, T.1 - a.1, T.2 - a.2, (MAX_ITER (α := ℝ))) f >>= K) =
          .ok (⟨Gen.angle.adjlon (g.1 + (Rs.idx set.nodes id).extent.west),
            g.2 + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : Gen.engine.Coord ℝ) ∧
        x4_len (g.1 + (s g).1, g.2 + (s g).2) T ≤ 2e-12 * L := by
    intro f K hf' hK
    obtain ⟨g₀, g0D, m, mp, r1, r2, hrun⟩ := x4_loop (ε := Gen.engine.TransformError) s D T L (|a.1| + |a.2|) L0 hD hL small
      (fun g m => (set, id, T.1, T.2, g.1, g.2, m)) f hf' 8
      (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) (T.1 - a.1, T.2 - a.2)
      (by norm_num) (by simp [Std.Legacy.Range.size, Rs.loopFuel]) h0 first
    have ten : (MAX_ITER (α := ℝ)) = ((8 : ℕ) : ℤ) + 2 := by simp [MAX_ITER]
    refine ⟨_, hD g₀ g0D, ?_, ?_⟩
    · rw [ten, hrun]
      exact hK (T.1 - (s g₀).1, T.2 - (s g₀).2) m mp
    have e2 : x4_len ((T.1 - (s g₀).1) + (s (T.1 - (s g₀).1, T.2 - (s g₀).2)).1,
        (T.2 - (s g₀).2) + (s (T.1 - (s g₀).1, T.2 - (s g₀).2)).2) T
        = x4_len (s (T.1 - (s g₀).1, T.2 - (s g₀).2)) (s g₀) := by
      simp only [x4_len]
      congr 2 <;> ring
    have e1 : x4_len (T.1 - (s g₀).1, T.2 - (s g₀).2) g₀ = |g₀.1 + (s g₀).1 - T.1| + |g₀.2 + (s g₀).2 - T.2| := by
      simp only [x4_len]
      rw [abs_sub_comm (g₀.1 + (s g₀).1), abs_sub_comm (g₀.2 + (s g₀).2)]
      congr 2 <;> ring
    dsimp only
    rw [e2]
    refine le_trans (hL _ (hD g₀ g0D) g₀ g0D) ?_
    rw [e1, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) L0
  refine key _ _ ?_ ?_
  · intro i g m hg hm
    dsimp only
    rw [if_neg (not_not.mpr hm), hs g hg]
    dsimp only
    simp only [TOL2, num_le, num_mul, num_add, num_sub]
    have t : (1.0e-12 : ℝ) = 1e-12 := by norm_num
    have u : ∀ x y z : ℝ, x - (x + y - z) = z - y := by intros; ring
    simp only [t, u]
    rfl
  · intro g m hm
    dsimp only
    rw [if_neg (by omega)]
    rfl


/-- What a horizontal grid holds: at least two nodes each way, all with data; shifts of at most `A`, and between neighbours a change of at
most `L / 2` for each unit of length. -/
structure X4Gentle (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (A L : ℝ) : Prop where
  wide : 2 ≤ node.width ∧ node.width ≤ 2147483647
  high : 2 ≤ node.height ∧ node.height ≤ 2147483647
  stepx : 0 < node.extent.res_x
  stepy : 0 < node.extent.res_y
  east : node.extent.east - node.extent.west = (node.width - 1) * node.extent.res_x
  north : node.extent.north - node.extent.south = (node.height - 1) * node.extent.res_y
  data : ∀ k l : ℤ, 0 ≤ k → k < node.width → 0 ≤ l → l < node.height → h_corner node k l = some (lon k l, lat k l) ∧ |lon k l| ≤ A ∧ |lat k l| ≤ A
  alongx : ∀ k l : ℤ, 0 ≤ k → k + 1 < node.width → 0 ≤ l → l < node.height →
    |lon (k + 1) l - lon k l| ≤ L / 2 * node.extent.res_x ∧ |lat (k + 1) l - lat k l| ≤ L / 2 * node.extent.res_x
  alongy : ∀ k l : ℤ, 0 ≤ k → k < node.width → 0 ≤ l → l + 1 < node.height →
    |lon k (l + 1) - lon k l| ≤ L / 2 * node.extent.res_y ∧ |lat k (l + 1) - lat k l| ≤ L / 2 * node.extent.res_y

/-- The shift of such a grid is contracting: two points are shifted by amounts that differ by at most `L` times their distance. -/
theorem x4_shift_lip (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (A L : ℝ) (L0 : 0 ≤ L) (G : X4Gentle node lon lat A L) (g g' : ℝ × ℝ) :
    x4_len (x4_shift node lon lat g) (x4_shift node lon lat g') ≤ L * x4_len g g' := by
  obtain ⟨wide, high, sx, sy, -, -, -, ax, ay⟩ := G
  have c : ∀ n i : ℤ, 2 ≤ n → (0 ≤ x4_clamp n i ∧ x4_clamp n i < n) ∧ (x4_clamp n (i + 1) = x4_clamp n i ∨ (x4_clamp n (i + 1) = x4_clamp n i + 1 ∧ x4_clamp n i + 1 < n)) :=
    fun n i h => by unfold x4_clamp; omega
  have zx : 0 ≤ L / 2 * node.extent.res_x := by positivity
  have zy : 0 ≤ L / 2 * node.extent.res_y := by positivity
  have one : ∀ v : ℤ → ℤ → ℝ, (∀ k l : ℤ, 0 ≤ k → k + 1 < node.width → 0 ≤ l → l < node.height → |v (k + 1) l - v k l| ≤ L / 2 * node.extent.res_x) →
      (∀ k l : ℤ, 0 ≤ k → k < node.width → 0 ≤ l → l + 1 < node.height → |v k (l + 1) - v k l| ≤ L / 2 * node.extent.res_y) →
      |x4_sheet (fun i j => v (x4_clamp node.width i) (x4_clamp node.height j)) (g.1 / node.extent.res_x) (g.2 / node.extent.res_y) -
        x4_sheet (fun i j => v (x4_clamp node.width i) (x4_clamp node.height j)) (g'.1 / node.extent.res_x) (g'.2 / node.extent.res_y)| ≤ L / 2 * x4_len g g' := by
    intro v hx hy
    have := x4_sheet_lip (fun i j => v (x4_clamp node.width i) (x4_clamp node.height j)) (L / 2 * node.extent.res_x) (L / 2 * node.extent.res_y) (fun i j => ?_) (fun i j => ?_)
      (g.1 / node.extent.res_x) (g.2 / node.extent.res_y) (g'.1 / node.extent.res_x) (g'.2 / node.extent.res_y)
    · rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos sx, abs_of_pos sy, mul_assoc, mul_div_cancel₀ _ sx.ne', mul_assoc, mul_div_cancel₀ _ sy.ne', ← mul_add] at this
      exact this
    · obtain ⟨a, b | ⟨b, d⟩⟩ := c node.width i wide.1
      · rw [b, sub_self, abs_zero]; exact zx
      · rw [b]; exact hx _ _ a.1 d (c node.height j high.1).1.1 (c node.height j high.1).1.2
    · obtain ⟨a, b | ⟨b, d⟩⟩ := c node.height j high.1
      · rw [b, sub_self, abs_zero]; exact zy
      · rw [b]; exact hy _ _ (c node.width i wide.1).1.1 (c node.width i wide.1).1.2 a.1 d
  have a := one lon (fun k l a b c d => (ax k l a b c d).1) (fun k l a b c d => (ay k l a b c d).1)
  have b := one lat (fun k l a b c d => (ax k l a b c d).2) (fun k l a b c d => (ay k l a b c d).2)
  unfold x4_len x4_shift at *
  dsimp only at *
  linarith

/-- So no two points of the grid are shifted onto one another when `L < 1`: the way back has one answer only. -/
theorem x4_shift_injective (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (A L : ℝ) (L0 : 0 ≤ L) (L1 : L < 1) (G : X4Gentle node lon lat A L) :
    Function.Injective fun g : ℝ × ℝ => (g.1 + (x4_shift node lon lat g).1, g.2 + (x4_shift node lon lat g).2) := by
  intro g g' h
  have l := x4_shift_lip node lon lat A L L0 G g g'
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
  have e1 : (x4_shift node lon lat g).1 - (x4_shift node lon lat g').1 = -(g.1 - g'.1) := by linarith
  have e2 : (x4_shift node lon lat g).2 - (x4_shift node lon lat g').2 = -(g.2 - g'.2) := by linarith
  unfold x4_len at l
  rw [e1, e2, abs_neg, abs_neg] at l
  have p := abs_nonneg (g.1 - g'.1)
  have q := abs_nonneg (g.2 - g'.2)
  have z : |g.1 - g'.1| + |g.2 - g'.2| = 0 := by nlinarith
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (by linarith))) (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))

/-- A file with one grid in it, that is not the null grid and holds no finer one: every point of its rectangle is found in that grid. -/
theorem x4_found (set : GridSet ℝ) (r : ℤ) (x y : ℝ) (hn : set.null = false) (hr : set.roots = #[r]) (hc : (Rs.idx set.nodes r).children = #[])
    (e0 : 0 ≤ (Rs.idx set.nodes r).extent.res_x) (e1 : 0 ≤ (Rs.idx set.nodes r).extent.res_y)
    (hx : (Rs.idx set.nodes r).extent.west ≤ x ∧ x ≤ (Rs.idx set.nodes r).extent.east) (hy : (Rs.idx set.nodes r).extent.south ≤ y ∧ y ≤ (Rs.idx set.nodes r).extent.north) :
    find_horizontal #[set] x y = some (.At set r) := by
  have eps : 0 ≤ (Rs.idx set.nodes r).extent.epsilon := by
    simp only [Extent.epsilon, num_add, num_mul, REL]; positivity
  have inside : point_in (Rs.idx set.nodes r).extent x y (Rs.idx set.nodes r).extent.epsilon = true := by
    generalize (Rs.idx set.nodes r).extent = e at *
    generalize e.epsilon = d at *
    unfold point_in
    simp only [num_add, num_sub, num_ge, num_le, num_lt, num_gt, id_run, id_pure]
    rw [if_neg (not_not.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩), if_neg (by linarith [hx.1] : ¬ x + d < e.west), if_neg (by linarith [hx.2] : ¬ e.east < x - d)]
    have : (decide (e.west ≤ x + d) && decide (x - d ≤ e.east)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    split_ifs <;> first | rfl | exact this
  have deep : GridSet.deepest set r x y .Horizontal = r := by
    have leaf : GridSet.child_at set r x y .Horizontal = none := by
      unfold GridSet.child_at
      rw [hc]; rfl
    unfold GridSet.deepest
    refine LotC.while_inv Rs.loopFuel r _ (· = r) (· = r) (fun _ => 0) rfl (by simp [Rs.loopFuel]) ?_
    rintro _ s rfl
    exact .inl ⟨s, by simp only [leaf]; rfl, rfl⟩
  have loc : GridSet.locate set x y .Horizontal = some (.Grid r) := by
    unfold GridSet.locate
    simp only [hn, hr, ← Array.forIn_toList, List.forIn_cons, inside, deep, Bool.false_eq_true, if_false, if_true]
    rfl
  unfold find_horizontal
  simp only [← Array.forIn_toList, List.forIn_cons, loc]
  rfl

/-- There and back through `hgridshift`, from what the file holds alone: one grid, all its nodes with data, whose shift is small against the
distance to its edges and changes slowly (`L < 1`; at `L = 1/1000` any shift up to a radian passes). The point comes back within
`2e-12 * L / (1 - L)` rad, on its height and its date. -/
theorem x4_there_and_back (self : Horizontal ℝ) (set : GridSet ℝ) (r : ℤ) (lon lat : ℤ → ℤ → ℝ) (A L : ℝ) (A0 : 0 ≤ A) (L0 : 0 ≤ L) (L1 : L < 1)
    (skip : self.prepare = .Skip) (hn : set.null = false) (hr : set.roots = #[r]) (hc : (Rs.idx set.nodes r).children = #[])
    (G : X4Gentle (Rs.idx set.nodes r) lon lat A L) (small : L ^ 9 * (2 * A) ≤ 1e-12) (c : Gen.engine.Coord ℝ) (turn : |c.x| + 2 * A ≤ Real.pi)
    (hx : (Rs.idx set.nodes r).extent.west + 2 * A ≤ c.x ∧ c.x ≤ (Rs.idx set.nodes r).extent.east - 2 * A)
    (hy : (Rs.idx set.nodes r).extent.south + 2 * A ≤ c.y ∧ c.y ≤ (Rs.idx set.nodes r).extent.north - 2 * A) :
    ∃ there back : Gen.engine.Coord ℝ, self.apply #[set] c .Forward = .ok there ∧ self.apply #[set] there .Inverse = .ok back ∧
      |back.x - c.x| + |back.y - c.y| ≤ 2e-12 * L / (1 - L) ∧ back.z = c.z ∧ back.t = c.t := by
  have nn : (#[set] : Array (GridSet ℝ)).all (fun s => s.null) = false := by simp [hn]
  have ne : (#[set] : Array (GridSet ℝ)).isEmpty = false := rfl
  have ent : ∀ w (c : Gen.engine.Coord ℝ), enter self.prepare w c = .ok c := fun w c => by simp [enter, skip, num_isFinite]
  have eps : 0 ≤ (Rs.idx set.nodes r).extent.epsilon := by
    have := G.stepx; have := G.stepy
    simp only [Extent.epsilon, num_add, num_mul, REL]; positivity
  have norm : ∀ x y, (Rs.idx set.nodes r).extent.west ≤ x ∧ x ≤ (Rs.idx set.nodes r).extent.east →
      h_normalize (Rs.idx set.nodes r).extent x y = (x - (Rs.idx set.nodes r).extent.west, y - (Rs.idx set.nodes r).extent.south) := by
    intro x y h
    unfold h_normalize
    simp only [num_sub, num_add, num_lt, num_gt, zero_lit, id_run, id_pure]
    rw [if_neg (by linarith [h.1]), if_neg (by linarith [h.2])]
  have hfind := fun x y => x4_found set r x y hn hr hc G.stepx.le G.stepy.le
  have bound : ∀ g, |(x4_shift (Rs.idx set.nodes r) lon lat g).1| ≤ A ∧ |(x4_shift (Rs.idx set.nodes r) lon lat g).2| ≤ A := by
    have k : ∀ n i : ℤ, 2 ≤ n → 0 ≤ x4_clamp n i ∧ x4_clamp n i < n := fun n i h => by unfold x4_clamp; omega
    intro g
    exact ⟨x4_sheet_bound _ A (fun i j => (G.data _ _ (k _ i G.wide.1).1 (k _ i G.wide.1).2 (k _ j G.high.1).1 (k _ j G.high.1).2).2.1) _ _,
      x4_sheet_bound _ A (fun i j => (G.data _ _ (k _ i G.wide.1).1 (k _ i G.wide.1).2 (k _ j G.high.1).1 (k _ j G.high.1).2).2.2) _ _⟩
  have read : ∀ g : ℝ × ℝ, 0 ≤ g.1 ∧ g.1 ≤ (Rs.idx set.nodes r).extent.east - (Rs.idx set.nodes r).extent.west → 0 ≤ g.2 ∧ g.2 ≤ (Rs.idx set.nodes r).extent.north - (Rs.idx set.nodes r).extent.south →
      h_interpolate (Rs.idx set.nodes r) g.1 g.2 = some (x4_shift (Rs.idx set.nodes r) lon lat g) := fun g a b =>
    x4_h_field _ lon lat g G.wide G.high G.stepx G.stepy (fun k l a b c d => (G.data k l a b c d).1) a.1 (G.east ▸ a.2) b.1 (G.north ▸ b.2)
  have lip := x4_shift_lip _ lon lat A L L0 G
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, p = (c.x - (Rs.idx set.nodes r).extent.west, c.y - (Rs.idx set.nodes r).extent.south) := ⟨_, rfl⟩
  have p1 : p.1 = c.x - (Rs.idx set.nodes r).extent.west := by rw [hp]
  have p2 : p.2 = c.y - (Rs.idx set.nodes r).extent.south := by rw [hp]
  have px := hx.1
  have px' := hx.2
  have py := hy.1
  have py' := hy.2
  obtain ⟨d, hd⟩ : ∃ d, d = x4_shift (Rs.idx set.nodes r) lon lat p := ⟨_, rfl⟩
  have dA := bound p
  rw [← hd] at dA
  have dA1 := abs_le.mp dA.1
  have dA2 := abs_le.mp dA.2
  have go : self.apply #[set] c .Forward = .ok ⟨c.x + d.1, c.y + d.2, c.z, c.t⟩ := by
    unfold Horizontal.apply
    dsimp only
    rw [if_neg (by simp [hn]), ent]
    have hr := read p ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [hp] at hr
    simp only [except_bind_ok, ne, Bool.false_eq_true, if_false, hfind c.x c.y ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, norm c.x c.y ⟨by linarith, by linarith⟩, not_false_eq_true, if_true, hr]
    rw [← hp, ← hd]
    rfl
  refine ⟨⟨c.x + d.1, c.y + d.2, c.z, c.t⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ × ℝ, T = (p.1 + d.1, p.2 + d.2) := ⟨_, rfl⟩
  have T1 : T.1 = p.1 + d.1 := by rw [hT]
  have T2 : T.2 = p.2 + d.2 := by rw [hT]
  have back : ∀ g : ℝ × ℝ, (T.1 - (x4_shift (Rs.idx set.nodes r) lon lat g).1, T.2 - (x4_shift (Rs.idx set.nodes r) lon lat g).2) ∈ {g : ℝ × ℝ | |g.1 - T.1| ≤ A ∧ |g.2 - T.2| ≤ A} := by
    intro g
    have := bound g
    constructor
    · rw [show T.1 - (x4_shift (Rs.idx set.nodes r) lon lat g).1 - T.1 = -(x4_shift (Rs.idx set.nodes r) lon lat g).1 by ring, abs_neg]; exact this.1
    · rw [show T.2 - (x4_shift (Rs.idx set.nodes r) lon lat g).2 - T.2 = -(x4_shift (Rs.idx set.nodes r) lon lat g).2 by ring, abs_neg]; exact this.2
  obtain ⟨g, gD, run, err⟩ := x4_converges self #[set] ⟨c.x + d.1, c.y + d.2, c.z, c.t⟩ ⟨c.x + d.1, c.y + d.2, c.z, c.t⟩ set r T _ (x4_shift (Rs.idx set.nodes r) lon lat)
    {g : ℝ × ℝ | |g.1 - T.1| ≤ A ∧ |g.2 - T.2| ≤ A} L L0 nn ne (ent _ _) (hfind _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    (by rw [norm _ _ ⟨by linarith, by linarith⟩, hT, p1, p2]; exact Prod.ext (by ring) (by ring))
    (fun g hg => by
      have a := abs_le.mp hg.1
      have b := abs_le.mp hg.2
      exact read g ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    ⟨by simp [A0], by simp [A0]⟩ rfl (fun g _ => back g) (back T) (fun g _ g' _ => lip g g')
    (le_trans (mul_le_mul_of_nonneg_left (by linarith [(bound T).1, (bound T).2]) (by positivity)) small)
  have a := abs_le.mp gD.1
  have b := abs_le.mp gD.2
  have tn := abs_le.mp (show |c.x| ≤ Real.pi - 2 * A by linarith)
  refine ⟨_, go, run, ?_, rfl, rfl⟩
  have straight : Gen.angle.adjlon (g.1 + (Rs.idx set.nodes r).extent.west) = g.1 + (Rs.idx set.nodes r).extent.west := by
    rw [Gen.angle.adjlon_eq, if_pos]
    rw [abs_lt]; norm_num; constructor <;> linarith
  dsimp only
  rw [straight, show g.1 + (Rs.idx set.nodes r).extent.west - c.x = g.1 - p.1 by linarith, show g.2 + (Rs.idx set.nodes r).extent.south - c.y = g.2 - p.2 by linarith]
  have h := lip p g
  have e : ∀ a b a' b' : ℝ, |a - b| ≤ |a + a' - (b + b')| + |b' - a'| := by
    intro a b a' b'
    have := abs_add_le (a + a' - (b + b')) (b' - a')
    rwa [show a + a' - (b + b') + (b' - a') = a - b by ring] at this
  have e1 := e g.1 p.1 (x4_shift (Rs.idx set.nodes r) lon lat g).1 (x4_shift (Rs.idx set.nodes r) lon lat p).1
  have e2 := e g.2 p.2 (x4_shift (Rs.idx set.nodes r) lon lat g).2 (x4_shift (Rs.idx set.nodes r) lon lat p).2
  unfold x4_len at h err
  dsimp only at err
  rw [T1, T2, hd] at err
  rw [abs_sub_comm p.1, abs_sub_comm p.2] at h
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end ProjModel.X4Field
