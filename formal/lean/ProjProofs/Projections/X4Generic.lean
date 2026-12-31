import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift` with a bilinear grid of three bands: there and back, height included -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Generic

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


theorem x4_sheet_bound (v : ℤ → ℤ → ℝ) (A : ℝ) (h : ∀ i j, |v i j| ≤ A) (X Y : ℝ) : |x4_sheet v X Y| ≤ A := by
  have l : ∀ (u : ℤ → ℝ) (X : ℝ), (∀ i, |u i| ≤ A) → |x4_line u X| ≤ A := fun u X hu =>
    x4_mean _ _ _ A (Int.fract_nonneg X) (Int.fract_lt_one X).le (hu _) (hu _)
  exact l _ Y fun j => l _ X fun i => h i j

/-- The band `s` as a sheet over the whole plane: the nodes `v` of the grid, and past an edge those of the edge. -/
noncomputable def x4_band (node : Node ℝ) (v : ℤ → ℤ → ℤ → ℝ) (s : ℤ) (g : ℝ × ℝ) : ℝ :=
  x4_sheet (fun i j => v s (x4_clamp node.width i) (x4_clamp node.height j)) ((g.1 - node.extent.west) * node.extent.inv_x) ((g.2 - node.extent.south) * node.extent.inv_y)

/-- The point is on the rectangle of the grid, edges included. -/
def X4On (node : Node ℝ) (g : ℝ × ℝ) : Prop :=
  (0 ≤ (g.1 - node.extent.west) * node.extent.inv_x ∧ (g.1 - node.extent.west) * node.extent.inv_x ≤ node.width - 1) ∧
    (0 ≤ (g.2 - node.extent.south) * node.extent.inv_y ∧ (g.2 - node.extent.south) * node.extent.inv_y ≤ node.height - 1)

/-- A bilinear grid of three bands, `bx` east, `by'` north and `bz` up, sides from 2 to `2^31 - 1`, that holds the value `v s i j` at every node. -/
structure X4Full (set : GridSet ℝ) (id : ℤ) (node : Node ℝ) (plan : Plan) (bx by' bz : ℤ) (v : ℤ → ℤ → ℤ → ℝ) : Prop where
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

theorem x4_read (set : GridSet ℝ) (id : ℤ) (node : Node ℝ) (plan : Plan) (bx by' bz : ℤ) (v : ℤ → ℤ → ℤ → ℝ) (F : X4Full set id node plan bx by' bz v) (g : ℝ × ℝ) (on : X4On node g) :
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

/-- From one node to the next the band `s` changes by at most `C` for each unit of length, along both axes. -/
def X4Slow (node : Node ℝ) (v : ℤ → ℤ → ℤ → ℝ) (s : ℤ) (C : ℝ) : Prop :=
  (∀ i j, 0 ≤ i → i + 1 < node.width → 0 ≤ j → j < node.height → |v s (i + 1) j - v s i j| * node.extent.inv_x ≤ C) ∧
    ∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j + 1 < node.height → |v s i (j + 1) - v s i j| * node.extent.inv_y ≤ C

/-- The length of a move, both axes added. -/
def x4_far (g g' : ℝ × ℝ) : ℝ := |g.1 - g'.1| + |g.2 - g'.2|

theorem x4_band_lip (node : Node ℝ) (v : ℤ → ℤ → ℤ → ℝ) (s : ℤ) (C : ℝ) (C0 : 0 ≤ C) (w : 2 ≤ node.width) (h : 2 ≤ node.height) (ix : 0 < node.extent.inv_x) (iy : 0 < node.extent.inv_y)
    (slow : X4Slow node v s C) (g g' : ℝ × ℝ) : |x4_band node v s g - x4_band node v s g'| ≤ C * x4_far g g' := by
  have hx : ∀ i j : ℤ, |v s (x4_clamp node.width (i + 1)) (x4_clamp node.height j) - v s (x4_clamp node.width i) (x4_clamp node.height j)| ≤ C / node.extent.inv_x := by
    intro i j
    rw [le_div_iff₀ ix]
    by_cases c : 0 ≤ i ∧ i + 1 < node.width
    · rw [show x4_clamp node.width (i + 1) = i + 1 by unfold x4_clamp; omega, show x4_clamp node.width i = i by unfold x4_clamp; omega]
      exact slow.1 _ _ c.1 c.2 (by unfold x4_clamp; omega) (by unfold x4_clamp; omega)
    · rw [show x4_clamp node.width (i + 1) = x4_clamp node.width i by unfold x4_clamp; omega, sub_self, abs_zero, zero_mul]; exact C0
  have hy : ∀ i j : ℤ, |v s (x4_clamp node.width i) (x4_clamp node.height (j + 1)) - v s (x4_clamp node.width i) (x4_clamp node.height j)| ≤ C / node.extent.inv_y := by
    intro i j
    rw [le_div_iff₀ iy]
    by_cases c : 0 ≤ j ∧ j + 1 < node.height
    · rw [show x4_clamp node.height (j + 1) = j + 1 by unfold x4_clamp; omega, show x4_clamp node.height j = j by unfold x4_clamp; omega]
      exact slow.2 _ _ (by unfold x4_clamp; omega) (by unfold x4_clamp; omega) c.1 c.2
    · rw [show x4_clamp node.height (j + 1) = x4_clamp node.height j by unfold x4_clamp; omega, sub_self, abs_zero, zero_mul]; exact C0
  refine (x4_sheet_lip _ _ _ hx hy _ _ _ _).trans (le_of_eq ?_)
  unfold x4_far
  rw [show (g.1 - node.extent.west) * node.extent.inv_x - (g'.1 - node.extent.west) * node.extent.inv_x = (g.1 - g'.1) * node.extent.inv_x by ring,
    show (g.2 - node.extent.south) * node.extent.inv_y - (g'.2 - node.extent.south) * node.extent.inv_y = (g.2 - g'.2) * node.extent.inv_y by ring, abs_mul, abs_mul, abs_of_pos ix, abs_of_pos iy]
  have a := ix.ne'
  have b := iy.ne'
  field_simp

theorem x4_loop {σ ε : Type} (f : ℕ → σ → Except ε (ForInStep σ)) (Inv : ℕ → σ → Prop) (Post : σ → Prop) (no : ∀ s, ¬ Inv 0 s)
    (step : ∀ n x s, Inv (n + 1) s → ∃ t, (f x s = .ok (.done t) ∧ Post t) ∨ (f x s = .ok (.yield t) ∧ Inv n t)) :
    ∀ (l : List ℕ) (n : ℕ) (s : σ), Inv n s → n ≤ l.length → ∃ t, forIn l s f = .ok t ∧ Post t := by
  intro l
  induction l with
  | nil => intro n s h le; obtain rfl : n = 0 := by simpa using le
           exact absurd h (no s)
  | cons a l ih =>
    intro n s h le
    rcases n with _ | n
    · exact absurd h (no s)
    · obtain ⟨t, ⟨e, p⟩ | ⟨e, p⟩⟩ := step n a s h
      · exact ⟨t, by rw [List.forIn_cons, e]; rfl, p⟩
      · obtain ⟨u, e', p'⟩ := ih n t p (by simpa using le)
        exact ⟨u, by rw [List.forIn_cons, e]; exact e', p'⟩

theorem x4_back (self : Generic ℝ) (sets : Array (GridSet ℝ)) (kind : String) (set : GridSet ℝ) (id : ℤ) (node : Node ℝ) (plan : Plan) (T : Gen.engine.Coord ℝ) (P : ℝ × ℝ) (S : ℝ × ℝ → Shift ℝ) (D : ℝ × ℝ → Prop) (A : ℝ)
    (hn : Rs.idx set.nodes id = node) (hp : plan_for set id kind self.model.interpolation self.model.height = some plan) (bil : plan.bilinear = true)
    (same : normalize_xy node.extent T.x T.y = (T.x, T.y)) (read : ∀ g, D g → g_interpolate set id g plan = some (S g)) (dT : D (T.x, T.y))
    (next : ∀ g, D g → D (T.x - (S g).x, T.y - (S g).y)) (tx : T.x = P.1 + (S P).x) (ty : T.y = P.2 + (S P).y)
    (lip : ∀ g, |(S g).x - (S P).x| + |(S g).y - (S P).y| ≤ x4_far g P / 1000) (A9 : A ≤ 1000000000) (start : x4_far (T.x, T.y) P ≤ A) :
    ∃ g, D g ∧ x4_far g P ≤ 2.01e-12 ∧ self.one sets kind .Full T .Inverse (.At set id) =
      .ok ⟨if node.extent.geographic = true then Gen.angle.adjlon (T.x - (S g).x) else T.x - (S g).x, T.y - (S g).y, T.z - (S g).z, T.t⟩ := by
  have shrink : ∀ g, x4_far (T.x - (S g).x, T.y - (S g).y) P ≤ x4_far g P / 1000 := by
    intro g
    refine le_trans (le_of_eq ?_) (lip g)
    unfold x4_far
    rw [tx, ty, show P.1 + (S P).x - (S g).x - P.1 = -((S g).x - (S P).x) by ring, show P.2 + (S P).y - (S g).y - P.2 = -((S g).y - (S P).y) by ring, abs_neg, abs_neg]
  have far0 : ∀ g, 0 ≤ x4_far g P := fun g => by unfold x4_far; positivity
  unfold Generic.one
  dsimp only
  rw [hp, hn]
  simp only [Rs.okOr, except_bind_ok, same, read _ dT, num_isFinite, not_true, or_self, if_false, Bool.false_eq_true, bil, if_true, num_sub]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize hf : (fun (x : ℕ) (s : GridSet ℝ × ℤ × Plan × Extent ℝ × ℝ × ℝ × Shift ℝ × ℝ × ℝ × ℤ) => _) = f
  have run := x4_loop f
    (fun n s => 1 ≤ n ∧ n ≤ 9 ∧ ∃ g sh, D g ∧ x4_far g P ≤ A / 1000 ^ (10 - n) ∧ s = (set, id, plan, node.extent, T.x, T.y, sh, g.1, g.2, (n : ℤ) + 1))
    (fun s => ∃ g, ∃ left : ℤ, D g ∧ x4_far g P ≤ 2.01e-12 ∧ left ≠ 0 ∧ s = (set, id, plan, node.extent, T.x, T.y, S g, T.x - (S g).x, T.y - (S g).y, left))
    (fun s h => by simpa using h.1) (by
      rintro n x s ⟨n1, n9, g, sh, dg, fg, rfl⟩
      have t1 : g.1 - (g.1 + (S g).x - T.x) = T.x - (S g).x := by ring
      have t2 : g.2 - (g.2 + (S g).y - T.y) = T.y - (S g).y := by ring
      have a1 := abs_add_le (g.1 - P.1) ((S g).x - (S P).x)
      have a2 := abs_add_le (g.2 - P.2) ((S g).y - (S P).y)
      have b1 := abs_sub_abs_le_abs_sub (g.1 - P.1) (-((S g).x - (S P).x))
      have b2 := abs_sub_abs_le_abs_sub (g.2 - P.2) (-((S g).y - (S P).y))
      rw [sub_neg_eq_add, abs_neg] at b1 b2
      rw [show g.1 - P.1 + ((S g).x - (S P).x) = g.1 + (S g).x - T.x by rw [tx]; ring] at a1 b1
      rw [show g.2 - P.2 + ((S g).y - (S P).y) = g.2 + (S g).y - T.y by rw [ty]; ring] at a2 b2
      have l := lip g
      have fe : x4_far g P = |g.1 - P.1| + |g.2 - P.2| := rfl
      by_cases c : (g.1 + (S g).x - T.x) * (g.1 + (S g).x - T.x) + (g.2 + (S g).y - T.y) * (g.2 + (S g).y - T.y) ≤ TOL2
      · refine ⟨(set, id, plan, node.extent, T.x, T.y, S g, T.x - (S g).x, T.y - (S g).y, (n : ℤ) + 1), .inl ⟨?_, g, (n : ℤ) + 1, dg, ?_, by omega, rfl⟩⟩
        · rw [← hf]
          dsimp only
          rw [if_neg (by push_cast; omega), read g dg]
          dsimp only
          rw [if_pos c, t1, t2]
          push_cast
          rw [add_sub_cancel_right]
          rfl
        · have c' : (g.1 + (S g).x - T.x) ^ 2 + (g.2 + (S g).y - T.y) ^ 2 ≤ (1e-12 : ℝ) ^ 2 := by
            refine le_trans (le_of_eq (by ring)) (c.trans (le_of_eq ?_))
            simp only [TOL2, num_ofScientific, num_mul]; norm_num
          have u1 : |g.1 + (S g).x - T.x| ≤ 1e-12 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (g.2 + (S g).y - T.y)]) (by norm_num)
          have u2 : |g.2 + (S g).y - T.y| ≤ 1e-12 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (g.1 + (S g).x - T.x)]) (by norm_num)
          norm_num at u1 u2 ⊢
          linarith
      · refine ⟨(set, id, plan, node.extent, T.x, T.y, S g, T.x - (S g).x, T.y - (S g).y, (n : ℤ) + 1), .inr ⟨?_, ?_, by omega, (T.x - (S g).x, T.y - (S g).y), S g, next g dg, ?_, rfl⟩⟩
        · rw [← hf]
          dsimp only
          rw [if_neg (by push_cast; omega), read g dg]
          dsimp only
          rw [if_neg c, t1, t2]
          push_cast
          rw [add_sub_cancel_right]
          rfl
        · by_contra z
          obtain rfl : n = 0 := by omega
          apply c
          have small : x4_far g P ≤ 1e-18 := by
            refine fg.trans ?_
            rw [div_le_iff₀ (by positivity)]
            norm_num
            linarith
          have u1 : |g.1 + (S g).x - T.x| ≤ 2e-18 := by
            have := abs_nonneg (g.2 - P.2); have := abs_nonneg ((S g).y - (S P).y); norm_num at small ⊢; linarith
          have u2 : |g.2 + (S g).y - T.y| ≤ 2e-18 := by
            have := abs_nonneg (g.1 - P.1); have := abs_nonneg ((S g).x - (S P).x); norm_num at small ⊢; linarith
          have w1 := sq_le_sq' (abs_le.mp u1).1 (abs_le.mp u1).2
          have w2 := sq_le_sq' (abs_le.mp u2).1 (abs_le.mp u2).2
          simp only [TOL2, num_ofScientific, num_mul]
          norm_num at w1 w2 ⊢
          nlinarith
        · refine (shrink g).trans ?_
          rw [show 10 - n = (10 - (n + 1)) + 1 by omega, pow_succ, ← div_div]
          linarith)
  obtain ⟨t, e, g, left, dg, fg, l0, rfl⟩ := run (List.range' 0 Rs.loopFuel) 9 (set, id, plan, node.extent, T.x, T.y, S (T.x, T.y), T.x - (S (T.x, T.y)).x, T.y - (S (T.x, T.y)).y, MAX_ITER (α := ℝ))
    ⟨by omega, by omega, (T.x - (S (T.x, T.y)).x, T.y - (S (T.x, T.y)).y), S (T.x, T.y), next _ dT, by
      refine (shrink _).trans ?_
      norm_num
      linarith, by simp [MAX_ITER]⟩ (by simp [Rs.loopFuel])
  refine ⟨g, dg, fg, ?_⟩
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [e]
  simp only [except_bind_ok, if_neg l0]
  rfl

/-- The numbers of the extent agree: positive steps, and the east and north edges are the last nodes. -/
structure X4Extent (node : Node ℝ) : Prop where
  ix : 0 < node.extent.inv_x
  iy : 0 < node.extent.inv_y
  rx : 0 ≤ node.extent.res_x
  ry : 0 ≤ node.extent.res_y
  east : (node.extent.east - node.extent.west) * node.extent.inv_x = node.width - 1

theorem x4_stay (node : Node ℝ) (E : X4Extent node) (g : ℝ × ℝ) (on : X4On node g) : normalize_xy node.extent g.1 g.2 = g := by
  obtain ⟨⟨a, b⟩, -⟩ := on
  have w : node.extent.west ≤ g.1 := by
    have := nonneg_of_mul_nonneg_left a E.ix; linarith
  have e : g.1 ≤ node.extent.east := by
    rw [← E.east] at b
    have := le_of_mul_le_mul_right b E.ix; linarith
  have r : 0 ≤ (REL : ℝ) := by simp only [REL, num_ofScientific]; norm_num
  have p : 0 ≤ node.extent.epsilon := by
    simp only [Extent.epsilon, num_add, num_mul]
    exact mul_nonneg (add_nonneg E.rx E.ry) r
  unfold normalize_xy
  simp only [num_sub, num_add, num_lt, id_run, id_pure, if_neg (show ¬ g.1 < node.extent.west - node.extent.epsilon by linarith),
    if_neg (show ¬ g.1 > node.extent.east + node.extent.epsilon by simp only [gt_iff_lt, not_lt]; linarith)]
  split <;> rfl

/-- There and back through a bilinear grid of three bands (`GEOGRAPHIC_3D_OFFSET`): `A` bounds the horizontal shift, and no point within `2 A` of the start along the axes leaves the grid.
When each horizontal band moves by at most one part in two thousand along each axis, the way back always answers, with the latitude and the longitude (or the metres) to `2.1e-15` and the height to `2.01e-12` times the slope `G` of the
height band. -/
theorem x4_round (self : Generic ℝ) (sets : Array (GridSet ℝ)) (kind : String) (set : GridSet ℝ) (id : ℤ) (node : Node ℝ) (plan : Plan) (bx by' bz : ℤ) (v : ℤ → ℤ → ℤ → ℝ)
    (F : X4Full set id node plan bx by' bz v) (E : X4Extent node) (hp : plan_for set id kind self.model.interpolation self.model.height = some plan) (C G A : ℝ) (P : Gen.engine.Coord ℝ)
    (C0 : 0 ≤ C) (G0 : 0 ≤ G) (slowx : X4Slow node v bx C) (slowy : X4Slow node v by' C) (slowz : X4Slow node v bz G) (small : 2 * (C * x4_unit plan) ≤ 1 / 1000)
    (bound : ∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → |v bx i j| * x4_unit plan ≤ A ∧ |v by' i j| * x4_unit plan ≤ A) (A9 : A ≤ 500000000)
    (room : ∀ g : ℝ × ℝ, |g.1 - P.x| ≤ 2 * A → |g.2 - P.y| ≤ 2 * A → X4On node g) (turn : node.extent.geographic = true → |P.x| + 2 * A ≤ Real.pi) :
    ∃ T Q, self.one sets kind .Full P .Forward (.At set id) = .ok T ∧ self.one sets kind .Full T .Inverse (.At set id) = .ok Q ∧
      |T.x - P.x| ≤ A ∧ |T.y - P.y| ≤ A ∧ |Q.x - P.x| + |Q.y - P.y| ≤ 2.1e-15 ∧ |Q.z - P.z| ≤ G * 2.01e-12 ∧ Q.t = P.t := by
  have u0 : 0 ≤ x4_unit plan := by
    unfold x4_unit; split
    · norm_num
    · simp only [ARCSEC, num_div, num_mul, num_pi, num_ofScientific]; positivity
  obtain ⟨S, hS⟩ : ∃ S : ℝ × ℝ → Shift ℝ, S = fun g => ⟨x4_band node v bx g * x4_unit plan, x4_band node v by' g * x4_unit plan, x4_band node v bz g⟩ := ⟨_, rfl⟩
  have read : ∀ g, X4On node g → g_interpolate set id g plan = some (S g) := fun g on => by rw [x4_read set id node plan bx by' bz v F g on, hS]
  have w := F.w.1
  have h := F.h.1
  have cap : ∀ g, |(S g).x| ≤ A ∧ |(S g).y| ≤ A := by
    intro g
    rw [hS]
    simp only [abs_mul, abs_of_nonneg u0]
    have one : ∀ s, (∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → |v s i j| * x4_unit plan ≤ A) → |x4_band node v s g| * x4_unit plan ≤ A := by
      intro s hs
      have := x4_sheet_bound (fun i j => v s (x4_clamp node.width i) (x4_clamp node.height j) * x4_unit plan) A (fun i j => by
        rw [abs_mul, abs_of_nonneg u0]
        exact hs _ _ (by unfold x4_clamp; omega) (by unfold x4_clamp; omega) (by unfold x4_clamp; omega) (by unfold x4_clamp; omega)) ((g.1 - node.extent.west) * node.extent.inv_x) ((g.2 - node.extent.south) * node.extent.inv_y)
      rw [← abs_of_nonneg u0, ← abs_mul]
      refine le_trans (le_of_eq ?_) this
      congr 1
      unfold x4_band x4_sheet x4_line
      ring
    exact ⟨one bx fun i j a b c d => (bound i j a b c d).1, one by' fun i j a b c d => (bound i j a b c d).2⟩
  have A0 : 0 ≤ A := (abs_nonneg _).trans (cap (0, 0)).1
  have onP : X4On node (P.x, P.y) := room _ (by simpa using A0) (by simpa using A0)
  have cP := cap (P.x, P.y)
  have go : self.one sets kind .Full P .Forward (.At set id) = .ok ⟨P.x + (S (P.x, P.y)).x, P.y + (S (P.x, P.y)).y, P.z + (S (P.x, P.y)).z, P.t⟩ := by
    unfold Generic.one
    dsimp only
    rw [hp, F.eq]
    simp only [Rs.okOr, except_bind_ok, x4_stay node E (P.x, P.y) onP, read _ onP, num_isFinite, not_true, or_self, if_false, Bool.false_eq_true, not_false_eq_true, if_true, num_add]
    rfl
  have near : ∀ g, X4On node (P.x + (S (P.x, P.y)).x - (S g).x, P.y + (S (P.x, P.y)).y - (S g).y) ∧ |P.x + (S (P.x, P.y)).x - (S g).x - P.x| ≤ 2 * A := by
    intro g
    have cg := cap g
    rw [abs_le, abs_le] at cg cP
    have k1 : |P.x + (S (P.x, P.y)).x - (S g).x - P.x| ≤ 2 * A := by rw [abs_le]; constructor <;> linarith [cg.1.1, cg.1.2, cP.1.1, cP.1.2]
    exact ⟨room _ k1 (by dsimp only; rw [abs_le]; constructor <;> linarith [cg.2.1, cg.2.2, cP.2.1, cP.2.2]), k1⟩
  have onT : X4On node (P.x + (S (P.x, P.y)).x, P.y + (S (P.x, P.y)).y) :=
    room _ (by dsimp only; rw [add_sub_cancel_left]; linarith [cP.1]) (by dsimp only; rw [add_sub_cancel_left]; linarith [cP.2])
  have lip : ∀ g, |(S g).x - (S (P.x, P.y)).x| + |(S g).y - (S (P.x, P.y)).y| ≤ x4_far g (P.x, P.y) / 1000 := by
    intro g
    have a := mul_le_mul_of_nonneg_right (x4_band_lip node v bx C C0 w h E.ix E.iy slowx g (P.x, P.y)) u0
    have b := mul_le_mul_of_nonneg_right (x4_band_lip node v by' C C0 w h E.ix E.iy slowy g (P.x, P.y)) u0
    have f0 : 0 ≤ x4_far g (P.x, P.y) := by unfold x4_far; positivity
    have c := mul_le_mul_of_nonneg_right small f0
    rw [hS]
    dsimp only
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg u0]
    linarith
  obtain ⟨g, dg, fg, back⟩ := x4_back self sets kind set id node plan ⟨P.x + (S (P.x, P.y)).x, P.y + (S (P.x, P.y)).y, P.z + (S (P.x, P.y)).z, P.t⟩ (P.x, P.y) S (X4On node) (2 * A)
    F.eq hp F.bil (x4_stay node E _ onT) read onT (fun g _ => (near g).1) rfl rfl lip (by linarith)
    (by unfold x4_far; dsimp only; rw [add_sub_cancel_left, add_sub_cancel_left]; linarith [cP.1, cP.2])
  have lg := lip g
  have e1 : P.x + (S (P.x, P.y)).x - (S g).x - P.x = -((S g).x - (S (P.x, P.y)).x) := by ring
  have e2 : P.y + (S (P.x, P.y)).y - (S g).y - P.y = -((S g).y - (S (P.x, P.y)).y) := by ring
  have same : (if node.extent.geographic = true then Gen.angle.adjlon (P.x + (S (P.x, P.y)).x - (S g).x) else P.x + (S (P.x, P.y)).x - (S g).x) = P.x + (S (P.x, P.y)).x - (S g).x := by
    split
    · rename_i geo
      have t := turn geo
      have n := (near g).2
      have k := abs_add_le (P.x + (S (P.x, P.y)).x - (S g).x - P.x) P.x
      rw [sub_add_cancel] at k
      rw [Gen.angle.adjlon_eq, if_pos (by norm_num at t n k ⊢; linarith)]
    · rfl
  refine ⟨_, _, go, back, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only; rw [add_sub_cancel_left]; exact cP.1
  · dsimp only; rw [add_sub_cancel_left]; exact cP.2
  · dsimp only
    rw [same, e1, e2, abs_neg, abs_neg]
    norm_num at fg lg ⊢
    linarith
  · dsimp only
    rw [show P.z + (S (P.x, P.y)).z - (S g).z - P.z = -((S g).z - (S (P.x, P.y)).z) by ring, abs_neg, hS]
    exact (x4_band_lip node v bz G G0 w h E.ix E.iy slowz g (P.x, P.y)).trans (mul_le_mul_of_nonneg_left fg G0)

end ProjModel.X4Generic
