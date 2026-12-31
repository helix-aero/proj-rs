import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # One grid, three readers: `gridshift`, `hgridshift` and `vgridshift` give the same shift -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Agree

open Gen.projections.gridshift LotC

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

theorem x4_line_node (v : ℤ → ℝ) (i : ℤ) : x4_line v i = v i := by simp [x4_line]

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

/-- The band `s` as a sheet over the whole plane: the nodes `v` of the grid, and past an edge those of the edge. -/
noncomputable def x4_band (node : Node ℝ) (v : ℤ → ℤ → ℤ → ℝ) (s : ℤ) (g : ℝ × ℝ) : ℝ :=
  x4_sheet (fun i j => v s (x4_clamp node.width i) (x4_clamp node.height j)) ((g.1 - node.extent.west) * node.extent.inv_x) ((g.2 - node.extent.south) * node.extent.inv_y)

/-- The point is on the rectangle of the grid, edges included. -/
def X4On (node : Node ℝ) (g : ℝ × ℝ) : Prop :=
  (0 ≤ (g.1 - node.extent.west) * node.extent.inv_x ∧ (g.1 - node.extent.west) * node.extent.inv_x ≤ node.width - 1) ∧
    (0 ≤ (g.2 - node.extent.south) * node.extent.inv_y ∧ (g.2 - node.extent.south) * node.extent.inv_y ≤ node.height - 1)

/-- A bilinear grid of three bands, `bx` east, `by'` north and `bz` up, sides from 2 to `2^31 - 1`, that holds the value `v s i j` at every node. -/
structure X4Three (set : GridSet ℝ) (id : ℤ) (node : Node ℝ) (plan : Plan) (bx by' bz : ℤ) (v : ℤ → ℤ → ℤ → ℝ) : Prop where
  eq : Rs.idx set.nodes id = node
  x : plan.x = some bx
  y : plan.y = some by'
  z : plan.z = some bz
  bil : plan.bilinear = true
  w : 2 ≤ node.width ∧ node.width ≤ 2147483647
  h : 2 ≤ node.height ∧ node.height ≤ 2147483647
  data : ∀ s i j : ℤ, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → sample_raw node s i j = some (v s i j)

/-- The unit of the two horizontal bands: metres on a projected CRS, seconds of arc else. -/
noncomputable def x4_unit (plan : Plan) : ℝ := if plan.easting = true then 1 else ARCSEC

theorem x4_read (set : GridSet ℝ) (id : ℤ) (node : Node ℝ) (plan : Plan) (bx by' bz : ℤ) (v : ℤ → ℤ → ℤ → ℝ) (F : X4Three set id node plan bx by' bz v) (g : ℝ × ℝ) (on : X4On node g) :
    g_interpolate set id g plan = some ⟨x4_band node v bx g * x4_unit plan, x4_band node v by' g * x4_unit plan, x4_band node v bz g⟩ := by
  have pick : ∀ (w : ℤ) (X : ℝ), 2 ≤ w → 0 ≤ X → X ≤ w - 1 → ∃ i : ℤ, 0 ≤ i ∧ i + 1 < w ∧ (i : ℝ) ≤ X ∧ X ≤ i + 1 := by
    intro w X w2 X0 X1
    have f0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
    by_cases c : ⌊X⌋ + 1 < w
    · exact ⟨⌊X⌋, f0, c, Int.floor_le X, (Int.lt_floor_add_one X).le⟩
    · have a : (w : ℝ) - 1 ≤ ⌊X⌋ := by exact_mod_cast (show w - 1 ≤ ⌊X⌋ by omega)
      have b := Int.floor_le X
      exact ⟨w - 2, by omega, by omega, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨hn, px, py, pz, bil, hw, hh, data⟩ := F
  obtain ⟨⟨e0, e1⟩, ⟨n0, n1⟩⟩ := on
  unfold g_interpolate x4_band
  simp only [hn, num_sub, num_mul, num_ofInt]
  generalize (g.1 - node.extent.west) * node.extent.inv_x = X at *
  generalize (g.2 - node.extent.south) * node.extent.inv_y = Y at *
  obtain ⟨i, i0, i1, il, ih⟩ := pick node.width X hw.1 e0 e1
  obtain ⟨j, j0, j1, jl, jh⟩ := pick node.height Y hh.1 n0 n1
  obtain ⟨kx, fx, sx, cx⟩ := x4_axis i node.width X i0 i1 hw.2 il ih
  obtain ⟨ky, fy, sy, cy⟩ := x4_axis j node.height Y j0 j1 hh.2 jl jh
  have k0 : 0 ≤ kx := by omega
  have k1 : kx + 1 < node.width := by omega
  have l0 : 0 ≤ ky := by omega
  have l1 : ky + 1 < node.height := by omega
  have cl : ∀ n k : ℤ, 0 ≤ k → k < n → x4_clamp n k = k := fun n k a b => by unfold x4_clamp; omega
  have same : ∀ v : ℤ → ℤ → ℝ, x4_sheet (fun i j => v (x4_clamp node.width i) (x4_clamp node.height j)) X Y = bilinear fx fy (v kx ky) (v (kx + 1) ky) (v kx (ky + 1)) (v (kx + 1) (ky + 1)) := by
    intro v
    have bx : (kx : ℝ) ≤ X ∧ X ≤ kx + 1 ∧ fx = X - kx := by
      rcases cx with ⟨a, b⟩ | ⟨a, b, c, d⟩
      · rw [a]; exact ⟨il, ih, b⟩
      · rw [a, b, c]; push_cast; exact ⟨le_refl _, by linarith, by ring⟩
    have by' : (ky : ℝ) ≤ Y ∧ Y ≤ ky + 1 ∧ fy = Y - ky := by
      rcases cy with ⟨a, b⟩ | ⟨a, b, c, d⟩
      · rw [a]; exact ⟨jl, jh, b⟩
      · rw [a, b, c]; push_cast; exact ⟨le_refl _, by linarith, by ring⟩
    unfold x4_sheet
    rw [x4_line_closed _ ky _ by'.1 by'.2.1]
    simp only [x4_line_closed _ kx _ bx.1 bx.2.1, cl node.width kx k0 (by omega), cl node.width (kx + 1) (by omega) k1, cl node.height ky l0 (by omega), cl node.height (ky + 1) (by omega) l1, ← bx.2.2, ← by'.2.2]
    simp only [bilinear, id_run, id_pure, num_add, num_mul, num_sub, one_lit]
    ring
  simp only [sx, sy, Option.bind_eq_bind, Option.bind_some, px, py, pz, bil, if_true]
  simp only [g_shift, px, py, pz, data _ kx ky k0 (by omega) l0 (by omega), data _ (kx + 1) ky (by omega) k1 l0 (by omega), data _ kx (ky + 1) k0 (by omega) (by omega) l1,
    data _ (kx + 1) (ky + 1) (by omega) k1 (by omega) l1, Option.bind_eq_bind, Option.bind_some, ← same (v bx), ← same (v by'), ← same (v bz)]
  unfold finish_shift x4_unit
  simp only [px, py, Option.isSome_some, true_and, id_run, id_pure]
  by_cases e : plan.easting = true
  · simp [e]
  · simp [e]

theorem x4_line_same (v v' : ℤ → ℝ) (w : ℤ) (X : ℝ) (X0 : 0 ≤ X) (X1 : X ≤ w - 1) (h : ∀ i, 0 ≤ i → i < w → v i = v' i) : x4_line v X = x4_line v' X := by
  have a : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
  have b : (⌊X⌋ : ℝ) ≤ w - 1 := (Int.floor_le X).trans X1
  have b' : ⌊X⌋ < w := by have : ((⌊X⌋ : ℤ) : ℝ) < w := by linarith
                          exact_mod_cast this
  unfold x4_line
  rw [h _ a b']
  by_cases c : ⌊X⌋ + 1 < w
  · rw [h _ (by omega) c]
  · have e : ⌊X⌋ = w - 1 := by omega
    have z : Int.fract X = 0 := by
      have := Int.floor_le X
      rw [← Int.self_sub_floor, e]; rw [e] at this; push_cast at this ⊢; linarith
    rw [z, zero_mul, zero_mul]

theorem x4_sheet_same (v v' : ℤ → ℤ → ℝ) (w h : ℤ) (X Y : ℝ) (X0 : 0 ≤ X) (X1 : X ≤ w - 1) (Y0 : 0 ≤ Y) (Y1 : Y ≤ h - 1) (e : ∀ i j, 0 ≤ i → i < w → 0 ≤ j → j < h → v i j = v' i j) : x4_sheet v X Y = x4_sheet v' X Y :=
  x4_line_same _ _ h Y Y0 Y1 fun j j0 j1 => x4_line_same _ _ w X X0 X1 fun i i0 i1 => e i j i0 i1 j0 j1

/-- The band numbers and the unit are read alike by the two ways of describing a grid: seconds of arc, longitude to the east. -/
theorem x4_readers (set : GridSet ℝ) (id : ℤ) (node : Node ℝ) (plan : Plan) (bx by' bz : ℤ) (v : ℤ → ℤ → ℤ → ℝ) (F : X4Three set id node plan bx by' bz v) (geo : node.extent.geographic = true) (deg : plan.easting = false)
    (spec : node.horizontal = some ⟨by', bx, ARCSEC, true⟩) (nodata : ∀ s i j, node.nodata ≠ some (v s i j)) (rx : 0 < node.extent.res_x ∧ node.extent.inv_x = 1 / node.extent.res_x) (ry : 0 < node.extent.res_y ∧ node.extent.inv_y = 1 / node.extent.res_y)
    (east : node.extent.east = node.extent.west + (node.width - 1) * node.extent.res_x) (north : node.extent.north = node.extent.south + (node.height - 1) * node.extent.res_y)
    (value : ∀ s i j, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → node.value s i j = some (v s i j))
    (lon lat : ℝ) (x0 : node.extent.west ≤ lon) (x1 : lon ≤ node.extent.east) (y0 : node.extent.south ≤ lat) (y1 : lat ≤ node.extent.north) :
    ∃ X Y Z : ℝ, g_interpolate set id (lon, lat) plan = some ⟨X, Y, Z⟩ ∧ h_interpolate node (lon - node.extent.west) (lat - node.extent.south) = some (X, Y) ∧ bilinear_sample node bz lon lat = .ok Z := by
  have w := F.w
  have h := F.h
  have cx : (lon - node.extent.west) * node.extent.inv_x = (lon - node.extent.west) / node.extent.res_x := by rw [rx.2]; ring
  have cy : (lat - node.extent.south) * node.extent.inv_y = (lat - node.extent.south) / node.extent.res_y := by rw [ry.2]; ring
  have X0 : 0 ≤ (lon - node.extent.west) / node.extent.res_x := div_nonneg (by linarith) rx.1.le
  have X1 : (lon - node.extent.west) / node.extent.res_x ≤ node.width - 1 := by rw [div_le_iff₀ rx.1]; linarith
  have Y0 : 0 ≤ (lat - node.extent.south) / node.extent.res_y := div_nonneg (by linarith) ry.1.le
  have Y1 : (lat - node.extent.south) / node.extent.res_y ≤ node.height - 1 := by rw [div_le_iff₀ ry.1]; linarith
  have ok : ∀ s i j, node.nodata_value (v s i j) = false := by
    intro s i j
    unfold Node.nodata_value
    cases hn : node.nodata with
    | none => simp [num_isNan]
    | some n =>
      have : v s i j ≠ n := fun e => nodata s i j (by rw [hn, e])
      simp [num_eq, this, num_isNan]
  have g := x4_read set id node plan bx by' bz v F (lon, lat) ⟨by dsimp only; rw [cx]; exact ⟨X0, X1⟩, by dsimp only; rw [cy]; exact ⟨Y0, Y1⟩⟩
  refine ⟨_, _, _, g, ?_, ?_⟩
  · refine (x4_h_field node (fun i j => v bx i j * ARCSEC) (fun i j => v by' i j * ARCSEC) (lon - node.extent.west, lat - node.extent.south) w h rx.1 ry.1 (fun k l k0 k1 l0 l1 => ?_)
      (by dsimp only; linarith) (by dsimp only; linarith) (by dsimp only; linarith) (by dsimp only; linarith)).trans ?_
    · unfold h_corner
      simp only [spec, Option.bind_eq_bind, Option.bind_some, value _ k l k0 k1 l0 l1, ok]
      simp [round_factor, Gen.projections.gridshift.f32_from_f64, num_mul, Num.toF32]
    · have m : ∀ (u : ℤ → ℤ → ℝ) (q X Y : ℝ), x4_sheet (fun i j => u i j * q) X Y = x4_sheet u X Y * q := by intro u q X Y; unfold x4_sheet x4_line; ring
      unfold x4_shift x4_band x4_unit
      dsimp only
      rw [cx, cy, deg, m (fun i j => v bx (x4_clamp node.width i) (x4_clamp node.height j)), m (fun i j => v by' (x4_clamp node.width i) (x4_clamp node.height j))]
      simp
  · have full : X4Full node bz (v bz) := ⟨geo, ⟨by omega, w.2⟩, ⟨by omega, h.2⟩, by rw [rx.2]; exact one_div_pos.mpr rx.1, by rw [ry.2]; exact one_div_pos.mpr ry.1,
      by rw [east, rx.2]; field_simp [rx.1.ne']; ring, by rw [north, ry.2]; field_simp [ry.1.ne']; ring, fun i j i0 i1 j0 j1 => ⟨value _ i j i0 i1 j0 j1, ok _ _ _⟩⟩
    rw [x4_sample_field node bz _ full lon lat (.inl ⟨x0, x1⟩) ⟨y0, y1⟩]
    unfold x4_field x4_band
    dsimp only
    refine congrArg _ (x4_sheet_same _ _ node.width node.height _ _ (by rw [cx]; exact X0) (by rw [cx]; exact X1) (by rw [cy]; exact Y0) (by rw [cy]; exact Y1) fun i j i0 i1 j0 j1 => ?_)
    have a : x4_col node i = i := by unfold x4_col; split_ifs; exact Int.emod_eq_of_lt i0 i1; omega
    have b : x4_row node j = j := by unfold x4_row; omega
    rw [a, b, show x4_clamp node.width i = i by unfold x4_clamp; omega, show x4_clamp node.height j = j by unfold x4_clamp; omega]

end ProjModel.X4Agree
