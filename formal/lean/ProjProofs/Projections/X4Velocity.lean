import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.deformation.s09

/-! # The velocities that the two grids of `deformation` give: one sheet for each axis, without a jump -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Velocity

open Gen.projections.models.deformation Gen.projections.models.grid LotC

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

/-- The sheet of a field that is affine is this field. -/
theorem x4_sheet_affine (m a b X Y : ℝ) : x4_sheet (fun i j => m + i * a + j * b) X Y = m + X * a + Y * b := by
  unfold x4_sheet x4_line Int.fract
  push_cast
  ring

theorem x4_trunc (v : ℝ) (h0 : 0 ≤ v) (h : v < 2147483647) : trunc_i32 (Num.floor v) = ⌊v⌋ := by
  have up : ⌊v⌋ < 2147483647 := by rw [Int.floor_lt]; exact_mod_cast h
  have f0 : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr h0
  unfold trunc_i32
  rw [num_floor]
  exact satInt_int _ _ _ (by norm_num; omega) (by norm_num; omega)

/-- The band `b` of the grid holds the value `V i j` at the node of column `i` and row `j`, from the south-west corner, and none is marked as missing. -/
def X4Data (g : Grid ℝ) (b : ℤ) (V : ℤ → ℤ → ℝ) : Prop :=
  ∀ i j, 0 ≤ i → i < g.width → 0 ≤ j → j < g.height → g.value i j b = some (V i j) ∧ g.is_missing (V i j) = false

theorem x4_index (i : ℤ) (h0 : 0 ≤ i) (h1 : i < 2147483648) : index (α := ℝ) i = .ok i := by
  unfold index
  rw [if_pos ⟨h0, by norm_num; omega⟩]; rfl

theorem x4_node (g : Grid ℝ) (be bn : ℤ) (E N : ℤ → ℤ → ℝ) (he : X4Data g be E) (hn : X4Data g bn N) (i j : ℤ) (q : ℝ) (i0 : 0 ≤ i) (i1 : i < g.width) (j0 : 0 ≤ j) (j1 : j < g.height) :
    node g i j (be, bn) q = .ok (if q = 0 then (0, 0) else (E i j, N i j)) := by
  obtain ⟨a, a'⟩ := he i j i0 i1 j0 j1
  obtain ⟨b, b'⟩ := hn i j i0 i1 j0 j1
  unfold node
  simp only [num_eq, zero_lit, a, b, Option.filter_some, a', b', Bool.not_false, if_true, Option.map_some]
  by_cases c : q = 0
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl

theorem x4_wrap (w : ℤ) (h0 : 0 ≤ w) (h : w < 2147483648) : i32_width (α := ℝ) w = w := by
  unfold i32_width Rs.wrapI
  norm_num
  omega

/-- The place the code reads at along an axis, once the last node is snapped to the end of the last cell. -/
theorem x4_axis (w : ℤ) (X : ℝ) (w2 : 2 ≤ w) (wm : w < 2147483648) (X0 : 0 ≤ X) (X1 : X ≤ w - 1) :
    (0 ≤ ⌊X⌋ ∧ ⌊X⌋ + 1 < w) ∨ (⌊X⌋ + 1 = w ∧ X = ⌊X⌋) := by
  have f0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
  by_cases c : ⌊X⌋ + 1 < w
  · exact .inl ⟨f0, c⟩
  · have a : (w : ℝ) - 1 ≤ ⌊X⌋ := by exact_mod_cast (show w - 1 ≤ ⌊X⌋ by omega)
    have b := Int.floor_le X
    have e : (⌊X⌋ : ℝ) = w - 1 := by linarith
    exact .inr ⟨by have : (⌊X⌋ : ℝ) + 1 = w := by linarith
                   exact_mod_cast this, by linarith⟩

theorem x4_corners (g : Grid ℝ) (be bn : ℤ) (E N : ℤ → ℤ → ℝ) (he : X4Data g be E) (hn : X4Data g bn N) (hw : g.width < 2147483648) (hh : g.height < 2147483648) (i j : ℤ) (a b : ℝ)
    (i0 : 0 ≤ i) (i1 : i + 1 < g.width) (j0 : 0 ≤ j) (j1 : j + 1 < g.height) :
    (do
      let t1 ← index (α := ℝ) i
      let t3 ← index (α := ℝ) j
      let t7 ← node g t1 t3 (be, bn) ((1.0 - a) * (1.0 - b))
      let t8 ← node g (t1 + 1) t3 (be, bn) (a * (1.0 - b))
      let t9 ← node g t1 (t3 + 1) (be, bn) ((1.0 - a) * b)
      let t10 ← node g (t1 + 1) (t3 + 1) (be, bn) (a * b)
      pure ((1.0 - a) * (1.0 - b) * t7.1 + a * (1.0 - b) * t8.1 + (1.0 - a) * b * t9.1 + a * b * t10.1,
        (1.0 - a) * (1.0 - b) * t7.2 + a * (1.0 - b) * t8.2 + (1.0 - a) * b * t9.2 + a * b * t10.2)) =
    (.ok ((1 - b) * ((1 - a) * E i j + a * E (i + 1) j) + b * ((1 - a) * E i (j + 1) + a * E (i + 1) (j + 1)),
      (1 - b) * ((1 - a) * N i j + a * N (i + 1) j) + b * ((1 - a) * N i (j + 1) + a * N (i + 1) (j + 1))) : Except Gen.engine.TransformError (ℝ × ℝ)) := by
  have n : ∀ i j q, 0 ≤ i → i < g.width → 0 ≤ j → j < g.height → node g i j (be, bn) q = .ok (if q = 0 then (0, 0) else (E i j, N i j)) := fun i j q => x4_node g be bn E N he hn i j q
  have m : ∀ (q : ℝ) (e n : ℝ), q * (if q = 0 then ((0 : ℝ), (0 : ℝ)) else (e, n)).1 = q * e ∧ q * (if q = 0 then ((0 : ℝ), (0 : ℝ)) else (e, n)).2 = q * n := by
    intro q e n
    by_cases c : q = 0
    · rw [if_pos c, c]; simp
    · rw [if_neg c]; exact ⟨rfl, rfl⟩
  rw [x4_index i i0 (by omega), x4_index j j0 (by omega)]
  simp only [bind, Except.bind]
  rw [n i j _ i0 (by omega) j0 (by omega)]
  dsimp only
  rw [n (i + 1) j _ (by omega) i1 j0 (by omega)]
  dsimp only
  rw [n i (j + 1) _ i0 (by omega) (by omega) j1]
  dsimp only
  rw [n (i + 1) (j + 1) _ (by omega) i1 (by omega) j1]
  dsimp only
  simp only [(m _ _ _).1, (m _ _ _).2, one_lit]
  refine congrArg Except.ok (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- The velocity read in the grid of `+xy_grids` is that of two sheets through its nodes, one for each axis, at every place of its rectangle, edges included. -/
theorem x4_horizontal_grid (g : Grid ℝ) (x y : ℝ) (be bn : ℤ) (E N : ℤ → ℤ → ℝ) (he : X4Data g be E) (hn : X4Data g bn N) (hw : 2 ≤ g.width ∧ g.width < 2147483648) (hh : 2 ≤ g.height ∧ g.height < 2147483648)
    (hx : 0 ≤ x / g.res_x ∧ x / g.res_x ≤ g.width - 1) (hy : 0 ≤ y / g.res_y ∧ y / g.res_y ≤ g.height - 1) :
    hgrid_interpolate g x y be bn = .ok (x4_sheet E (x / g.res_x) (y / g.res_y), x4_sheet N (x / g.res_x) (y / g.res_y)) := by
  unfold hgrid_interpolate
  dsimp only
  generalize x / g.res_x = X at *
  generalize y / g.res_y = Y at *
  have wm : (g.width : ℝ) ≤ 2147483647 := by exact_mod_cast (show g.width ≤ 2147483647 by omega)
  have hm : (g.height : ℝ) ≤ 2147483647 := by exact_mod_cast (show g.height ≤ 2147483647 by omega)
  rw [x4_trunc X hx.1 (by linarith), x4_trunc Y hy.1 (by linarith), x4_wrap g.width (by omega) hw.2, x4_wrap g.height (by omega) hh.2]
  have r : (0 : ℝ) < 10.0 * REL := by unfold REL; norm_num
  have fx0 : ¬ ⌊X⌋ < 0 := not_lt.mpr (Int.floor_nonneg.mpr hx.1)
  have fy0 : ¬ ⌊Y⌋ < 0 := not_lt.mpr (Int.floor_nonneg.mpr hy.1)
  have ax := x4_axis g.width X hw.1 hw.2 hx.1 hx.2
  have ay := x4_axis g.height Y hh.1 hh.2 hy.1 hy.2
  have dx : X - dim_i ⌊X⌋ = Int.fract X := rfl
  have dy : Y - dim_i ⌊Y⌋ = Int.fract Y := rfl
  have last : ∀ Z : ℝ, Z = ⌊Z⌋ → Int.fract Z = 0 := fun Z h => by unfold Int.fract; linarith
  rw [if_neg fx0, dx, dy]
  rcases ax with ⟨-, a1⟩ | ⟨a1, a2⟩ <;> rcases ay with ⟨-, b1⟩ | ⟨b1, b2⟩
  · rw [if_neg (show ¬ ⌊X⌋ ≥ g.width - 1 by omega), if_neg fy0, if_neg (show ¬ ⌊Y⌋ ≥ g.height - 1 by omega)]
    exact x4_corners g be bn E N he hn hw.2 hh.2 _ _ _ _ (not_lt.mp fx0) a1 (not_lt.mp fy0) b1
  · rw [if_neg (show ¬ ⌊X⌋ ≥ g.width - 1 by omega), if_neg fy0, if_pos (show ⌊Y⌋ ≥ g.height - 1 by omega), if_pos (show ⌊Y⌋ = g.height - 1 ∧ Int.fract Y < 10.0 * REL from ⟨by omega, by rw [last Y b2]; exact r⟩)]
    refine (x4_corners g be bn E N he hn hw.2 hh.2 _ _ _ _ (not_lt.mp fx0) a1 (by omega) (by omega)).trans ?_
    refine congrArg Except.ok (Prod.ext ?_ ?_) <;> simp only [x4_sheet, x4_line, last Y b2, one_lit, sub_add_cancel] <;> ring
  · rw [if_pos (show ⌊X⌋ ≥ g.width - 1 by omega), if_pos (show ⌊X⌋ = g.width - 1 ∧ Int.fract X < 10.0 * REL from ⟨by omega, by rw [last X a2]; exact r⟩), if_neg fy0, if_neg (show ¬ ⌊Y⌋ ≥ g.height - 1 by omega)]
    refine (x4_corners g be bn E N he hn hw.2 hh.2 _ _ _ _ (by omega) (by omega) (not_lt.mp fy0) b1).trans ?_
    refine congrArg Except.ok (Prod.ext ?_ ?_) <;> simp only [x4_sheet, x4_line, last X a2, one_lit, sub_add_cancel] <;> ring
  · rw [if_pos (show ⌊X⌋ ≥ g.width - 1 by omega), if_pos (show ⌊X⌋ = g.width - 1 ∧ Int.fract X < 10.0 * REL from ⟨by omega, by rw [last X a2]; exact r⟩), if_neg fy0,
      if_pos (show ⌊Y⌋ ≥ g.height - 1 by omega), if_pos (show ⌊Y⌋ = g.height - 1 ∧ Int.fract Y < 10.0 * REL from ⟨by omega, by rw [last Y b2]; exact r⟩)]
    refine (x4_corners g be bn E N he hn hw.2 hh.2 _ _ _ _ (by omega) (by omega) (by omega) (by omega)).trans ?_
    refine congrArg Except.ok (Prod.ext ?_ ?_) <;> simp only [x4_sheet, x4_line, last X a2, last Y b2, one_lit, sub_add_cancel] <;> ring

/-- A place of the rectangle of a grid, edges included. -/
structure X4On (g : Grid ℝ) (lam phi : ℝ) : Prop where
  east : g.west ≤ lam ∧ lam ≤ g.east
  north : g.south ≤ phi ∧ phi ≤ g.north
  steps : 0 < g.res_x ∧ 0 < g.res_y
  last : g.east = g.west + (g.width - 1) * g.res_x ∧ g.north = g.south + (g.height - 1) * g.res_y

theorem x4_place (g : Grid ℝ) (lam phi : ℝ) (h : X4On g lam phi) :
    (0 ≤ (lam - g.west) / g.res_x ∧ (lam - g.west) / g.res_x ≤ g.width - 1) ∧ (0 ≤ (phi - g.south) / g.res_y ∧ (phi - g.south) / g.res_y ≤ g.height - 1) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨rx, ry⟩, ⟨e, f⟩⟩ := h
  refine ⟨⟨div_nonneg (by linarith) rx.le, ?_⟩, ⟨div_nonneg (by linarith) ry.le, ?_⟩⟩
  · rw [div_le_iff₀ rx]; linarith
  · rw [div_le_iff₀ ry]; linarith

theorem x4_pick (g : Grid ℝ) (lam phi : ℝ) (h : X4On g lam phi) : pick #[g] lam phi = .ok g := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨rx, ry⟩, -⟩ := h
  have e0 : 0 ≤ (g.res_x + g.res_y) * (REL : ℝ) := by unfold REL; exact mul_nonneg (by linarith) (by norm_num)
  have k : Grid.contains g lam phi ((g.res_x + g.res_y) * REL) = true := by
    generalize (g.res_x + g.res_y) * (REL : ℝ) = e at *
    unfold Grid.contains
    dsimp only
    rw [if_neg (not_not.mpr (show phi + e ≥ g.south ∧ phi - e ≤ g.north from ⟨by linarith, by linarith⟩))]
    have r : (decide (lam + e ≥ g.west) && decide (lam - e ≤ g.east)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨by linarith, by linarith⟩
    rw [if_neg (show ¬ lam + e < g.west by linarith), if_neg (show ¬ lam - e > g.east by linarith)]
    by_cases q : g.geographic = true
    · rw [if_pos q]; exact r
    · rw [if_neg q]; exact r
  unfold pick
  simp only [num_mul, num_add] at k ⊢
  simp [k, Rs.okOr]

theorem x4_horizontal (g : Grid ℝ) (lam phi : ℝ) (E N : ℤ → ℤ → ℝ) (he : X4Data g (horizontal_layout g).1 E) (hn : X4Data g (horizontal_layout g).2.1 N)
    (hw : 2 ≤ g.width ∧ g.width < 2147483648) (hh : 2 ≤ g.height ∧ g.height < 2147483648) (h : X4On g lam phi) :
    sample_horizontal #[g] lam phi = .ok (x4_sheet E ((lam - g.west) / g.res_x) ((phi - g.south) / g.res_y) * (horizontal_layout g).2.2,
      x4_sheet N ((lam - g.west) / g.res_x) ((phi - g.south) / g.res_y) * (horizontal_layout g).2.2) := by
  obtain ⟨px, py⟩ := x4_place g lam phi h
  have e0 : 0 ≤ (g.res_x + g.res_y) * (REL : ℝ) := by unfold REL; exact mul_nonneg (by linarith [h.steps.1, h.steps.2]) (by norm_num)
  unfold sample_horizontal
  rw [x4_pick g lam phi h]
  simp only [bind, Except.bind]
  rw [if_neg (show ¬ lam - g.west + (g.res_x + g.res_y) * REL < 0.0 by rw [zero_lit]; linarith [h.east.1]),
    if_neg (show ¬ lam - g.west - (g.res_x + g.res_y) * REL > g.east - g.west by linarith [h.east.2]), x4_horizontal_grid g _ _ _ _ E N he hn hw hh px py]
  rfl

theorem x4_vertical (g : Grid ℝ) (lam phi : ℝ) (U : ℤ → ℤ → ℝ) (hu : X4Data g 0 U) (hw : 2 ≤ g.width ∧ g.width < 2147483648) (hh : 2 ≤ g.height ∧ g.height < 2147483648)
    (geo : g.geographic = true) (h : X4On g lam phi) :
    sample_vertical #[g] lam phi = .ok (x4_sheet U ((lam - g.west) / g.res_x) ((phi - g.south) / g.res_y)) := by
  obtain ⟨px, py⟩ := x4_place g lam phi h
  have wm : (g.width : ℝ) ≤ 2147483647 := by exact_mod_cast (show g.width ≤ 2147483647 by omega)
  have hm : (g.height : ℝ) ≤ 2147483647 := by exact_mod_cast (show g.height ≤ 2147483647 by omega)
  unfold sample_vertical
  rw [x4_pick g lam phi h]
  simp only [bind, Except.bind]
  rw [if_neg (not_not.mpr geo), if_neg (show ¬ lam < g.west by linarith [h.east.1]), if_neg (show ¬ lam > g.east by linarith [h.east.2])]
  simp only [num_sub, num_div]
  generalize (lam - g.west) / g.res_x = X at *
  generalize (phi - g.south) / g.res_y = Y at *
  rw [x4_trunc X px.1 (by linarith), x4_trunc Y py.1 (by linarith)]
  have fx0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr px.1
  have fy0 : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.mpr py.1
  have ax := x4_axis g.width X hw.1 hw.2 px.1 px.2
  have ay := x4_axis g.height Y hh.1 hh.2 py.1 py.2
  have ix : ⌊X⌋ < g.width := by omega
  have iy : ⌊Y⌋ < g.height := by omega
  have b1 : (decide (⌊X⌋ < 0) || decide (⌊Y⌋ < 0)) = false := by simp [fx0, fy0]
  have b2 : decide (⌊X⌋ ≥ g.width) = false := by simp [ix]
  have b3 : decide (⌊Y⌋ ≥ g.height) = false := by simp [iy]
  have i2 : 0 ≤ (if ⌊X⌋ + 1 ≥ g.width then g.width - 1 else ⌊X⌋ + 1) ∧ (if ⌊X⌋ + 1 ≥ g.width then g.width - 1 else ⌊X⌋ + 1) < g.width := by split_ifs <;> omega
  have j2 : 0 ≤ (if ⌊Y⌋ + 1 ≥ g.height then g.height - 1 else ⌊Y⌋ + 1) ∧ (if ⌊Y⌋ + 1 ≥ g.height then g.height - 1 else ⌊Y⌋ + 1) < g.height := by split_ifs <;> omega
  have last : ∀ Z : ℝ, Z = ⌊Z⌋ → Int.fract Z = 0 := fun Z h => by unfold Int.fract; linarith
  have qx : (if ⌊X⌋ + 1 ≥ g.width then g.width - 1 else ⌊X⌋ + 1) = ⌊X⌋ + 1 ∨ Int.fract X = 0 := by
    rcases ax with ⟨-, a⟩ | ⟨-, a⟩
    · exact .inl (if_neg (by omega))
    · exact .inr (last X a)
  have qy : (if ⌊Y⌋ + 1 ≥ g.height then g.height - 1 else ⌊Y⌋ + 1) = ⌊Y⌋ + 1 ∨ Int.fract Y = 0 := by
    rcases ay with ⟨-, a⟩ | ⟨-, a⟩
    · exact .inl (if_neg (by omega))
    · exact .inr (last Y a)
  have dx : X - Gen.projections.models.deformation.dim ⌊X⌋ = Int.fract X := rfl
  have dy : Y - Gen.projections.models.deformation.dim ⌊Y⌋ = Int.fract Y := rfl
  simp only [b1, x4_index _ fx0 (by omega), x4_index _ fy0 (by omega), b2, b3, Bool.false_eq_true, not_false_eq_true, if_true, if_false, dx, dy]
  generalize (if ⌊X⌋ + 1 ≥ g.width then g.width - 1 else ⌊X⌋ + 1) = i' at *
  generalize (if ⌊Y⌋ + 1 ≥ g.height then g.height - 1 else ⌊Y⌋ + 1) = j' at *
  obtain ⟨a, a'⟩ := hu _ _ fx0 ix fy0 iy
  obtain ⟨b, b'⟩ := hu _ _ i2.1 i2.2 fy0 iy
  obtain ⟨c, c'⟩ := hu _ _ fx0 ix j2.1 j2.2
  obtain ⟨d, d'⟩ := hu _ _ i2.1 i2.2 j2.1 j2.2
  simp only [a, b, c, d, Rs.okOr, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, a', b', c', d', Bool.false_eq_true, not_false_eq_true, if_true, bind, Except.bind, pure, Except.pure, one_lit, zero_lit, num_eq]
  have one : 0 + (1 - Int.fract X) * (1 - Int.fract Y) + Int.fract X * (1 - Int.fract Y) + (1 - Int.fract X) * Int.fract Y + Int.fract X * Int.fract Y = 1 := by ring
  rw [one, if_neg one_ne_zero, div_one]
  refine congrArg Except.ok ?_
  unfold x4_sheet x4_line
  rcases qx with rfl | qx <;> rcases qy with rfl | qy
  · ring
  · rw [qy]; ring
  · rw [qx]; ring
  · rw [qx, qy]; ring

/-- One step of `deformation` with its two grids full of values, at a point whose longitude and latitude are in both rectangles, edges included: the point moves, for
each unit of time, by the vector that has the values of the three sheets through the nodes, east, north and up of the ellipsoid there, in thousandths. -/
theorem x4_forward (self : Deformation ℝ) (c : Gen.engine.Coord ℝ) (g gz : Grid ℝ) (lam phi hgt dt : ℝ) (E N U : ℤ → ℤ → ℝ) (hs : self.grids = .Split #[g] #[gz])
    (place : Gen.engine.cartesian_to_geodetic self.earth c.x c.y c.z = (lam, phi, hgt)) (time : self.delta_t c.t = .ok dt)
    (he : X4Data g (horizontal_layout g).1 E) (hn : X4Data g (horizontal_layout g).2.1 N) (hu : X4Data gz 0 U) (geo : gz.geographic = true)
    (hw : 2 ≤ g.width ∧ g.width < 2147483648) (hh : 2 ≤ g.height ∧ g.height < 2147483648) (zw : 2 ≤ gz.width ∧ gz.width < 2147483648) (zh : 2 ≤ gz.height ∧ gz.height < 2147483648)
    (h : X4On g lam phi) (hz : X4On gz lam phi) :
    ∃ e n u : ℝ, e = x4_sheet E ((lam - g.west) / g.res_x) ((phi - g.south) / g.res_y) * (horizontal_layout g).2.2 ∧ n = x4_sheet N ((lam - g.west) / g.res_x) ((phi - g.south) / g.res_y) * (horizontal_layout g).2.2 ∧
      u = x4_sheet U ((lam - gz.west) / gz.res_x) ((phi - gz.south) / gz.res_y) ∧
      self.forward c = .ok ⟨c.x + dt / 1000 * (-Real.sin lam * e - Real.sin phi * Real.cos lam * n + Real.cos phi * Real.cos lam * u),
        c.y + dt / 1000 * (Real.cos lam * e - Real.sin phi * Real.sin lam * n + Real.cos phi * Real.sin lam * u), c.z + dt / 1000 * (Real.cos phi * n + Real.sin phi * u), c.t⟩ := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  unfold Deformation.forward Deformation.shift
  rw [time, place, hs]
  dsimp only
  rw [x4_horizontal g lam phi E N he hn hw hh h, x4_vertical gz lam phi U hu zw zh geo hz]
  simp only [bind, Except.bind, pure, Except.pure, enu_to_geocentric, num_sin, num_cos, show (1000.0 : ℝ) = 1000 by norm_num]
  refine congrArg Except.ok ?_
  congr 1 <;> ring

end ProjModel.X4Velocity
