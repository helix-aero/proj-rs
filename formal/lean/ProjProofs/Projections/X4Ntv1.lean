import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.ntv1.s02
import ProjModel.Gen.projections.gridshift.s06

/-! # NTv1: a sound file is accepted, and every record is the shift at its place on the ground -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Ntv1

open Gen.projections.gridshift Gen.projections.gridshift.ntv2 LotC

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

theorem x4_sheet_node (v : ℤ → ℤ → ℝ) (i j : ℤ) : x4_sheet v i j = v i j := by unfold x4_sheet; rw [x4_line_node, x4_line_node]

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

/-- The grid that `GridSet::from_ntv2` makes of a sub-grid, before it is put in the tree. -/
noncomputable def x4_made (g : NtvGrid ℝ) : Node ℝ :=
  { width := g.width, height := g.height, extent := g.extent, bottom_up := true, spp := 2, samples := tiles.Samples.Flat g.samples, scale := #[], offset := #[], nodata := none, meta' := #[],
    grid_name := g.grid_name, parent_name := g.parent_name, children := #[], inherit := none, horizontal := some { lat := 0, lon := 1, to_radian := 1.0, positive_east := true }, vertical := none }

theorem x4_made_corner (g : NtvGrid ℝ) (size : g.samples.size = (g.height * g.width * 2).toNat) (w1 : g.width ≤ 2147483647) (h1 : g.height ≤ 2147483647) (k l : ℤ) (k0 : 0 ≤ k) (k1 : k < g.width) (l0 : 0 ≤ l) (l1 : l < g.height) :
    h_corner (x4_made g) k l = some (Rs.idx g.samples ((l * g.width + k) * 2 + 1), Rs.idx g.samples ((l * g.width + k) * 2)) := by
  have p0 : 0 ≤ l * g.width := mul_nonneg l0 (by omega)
  have p1 : l * g.width + k + 1 ≤ g.height * g.width := by
    have := mul_le_mul_of_nonneg_right (show l + 1 ≤ g.height by omega) (show 0 ≤ g.width by omega)
    rw [add_mul, one_mul] at this; omega
  have read : ∀ i : ℤ, 0 ≤ i → i < g.height * g.width * 2 → Rs.getO g.samples i = some (Rs.idx g.samples i) := by
    intro i i0 i1
    have : i.toNat < g.samples.size := by rw [size]; omega
    unfold Rs.getO Rs.idx
    rw [Array.getElem?_eq_getElem this, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem this]; rfl
  have val : ∀ s : ℤ, 0 ≤ s → s < 2 → (x4_made g).value s k l = some (Rs.idx g.samples ((l * g.width + k) * 2 + s)) := by
    intro s s0 s1
    unfold Node.value x4_made
    dsimp only
    rw [if_neg (by omega), if_pos rfl, if_pos ⟨k0, by omega⟩, if_pos ⟨l0, by omega⟩, if_pos ⟨by omega, by omega⟩]
    simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, tiles.Samples.get]
    rw [read _ (by omega) (by omega)]
    simp [Rs.getO]
  have nd : ∀ v, (x4_made g).nodata_value v = false := by intro v; simp [Node.nodata_value, x4_made, num_isNan]
  unfold h_corner
  simp only [show (x4_made g).horizontal = some { lat := 0, lon := 1, to_radian := 1.0, positive_east := true } from rfl, Option.bind_eq_bind, Option.bind_some, val 0 (by omega) (by omega), val 1 (by omega) (by omega), nd]
  simp [round_factor, Gen.projections.gridshift.f32_from_f64, num_mul, one_lit, Num.toF32]

/-- The real number of 64 bits at byte `o`, most significant byte first. -/
noncomputable def x4_real (b : Array ℤ) (o : ℤ) : ℝ := ntv1.read_f64 (Rs.slice b o (o + 8))

theorem x4_total {σ ε : Type} (l : List ℤ) (f : ℤ → σ → Except ε (ForInStep σ)) (h : ∀ i s, ∃ t, f i s = .ok (.yield t)) (s : σ) : ∃ r, forIn l s f = .ok r := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons a l ih =>
    obtain ⟨t, ht⟩ := h a s
    obtain ⟨r, hr⟩ := ih t
    exact ⟨r, by rw [List.forIn_cons, ht]; exact hr⟩

theorem x4_total_range {σ ε : Type} (lo hi : ℤ) (f : ℤ → σ → Except ε (ForInStep σ)) (h : ∀ i s, ∃ t, f i s = .ok (.yield t)) (s : σ) : ∃ r, forIn (Rs.rangeI lo hi) s f = .ok r := by
  rw [← Array.forIn_toList]; exact x4_total _ f h s

/-- Two nested loops that write two numbers for each node leave these numbers at each node. -/
theorem x4_fill (w h : ℤ) (w0 : 0 ≤ w) (h0 : 0 ≤ h) (A B : ℤ → ℤ → ℝ) (s0 : Array ℝ) (size : s0.size = (h * w * 2).toNat) (f : ℤ → Array ℝ → Except Unit (ForInStep (Array ℝ))) (g : ℤ → ℤ → Array ℝ → Except Unit (ForInStep (Array ℝ)))
    (fg : ∀ r s s', forIn (Rs.rangeI 0 w) s (g r) = .ok s' → f r s = .ok (.yield s'))
    (gs : ∀ r c s, g r c s = .ok (.yield (Rs.setIdx (Rs.setIdx s ((r * w + c) * 2) (A r c)) ((r * w + c) * 2 + 1) (B r c)))) :
    ∃ s, forIn (Rs.rangeI 0 h) s0 f = .ok s ∧ s.size = (h * w * 2).toNat ∧ ∀ r c, 0 ≤ r → r < h → 0 ≤ c → c < w → Rs.idx s ((r * w + c) * 2) = A r c ∧ Rs.idx s ((r * w + c) * 2 + 1) = B r c := by
  have inner : ∀ r s, ∃ s', forIn (Rs.rangeI 0 w) s (g r) = .ok s' := fun r s => x4_total_range 0 w _ (fun c s => ⟨_, gs r c s⟩) s
  obtain ⟨s, hs⟩ := x4_total_range 0 h f (fun r s => by obtain ⟨s', e⟩ := inner r s; exact ⟨s', fg r s s' e⟩) s0
  refine ⟨s, hs, ?_⟩
  have keep : ∀ (r c r' c' : ℤ) (a : Array ℝ), a.size = (h * w * 2).toNat → 0 ≤ r → r < h → 0 ≤ c → c < w → 0 ≤ r' → 0 ≤ c' → c' < w →
      Rs.idx (Rs.setIdx (Rs.setIdx a ((r * w + c) * 2) (A r c)) ((r * w + c) * 2 + 1) (B r c)) ((r' * w + c') * 2) = (if r = r' ∧ c = c' then A r c else Rs.idx a ((r' * w + c') * 2)) ∧
      Rs.idx (Rs.setIdx (Rs.setIdx a ((r * w + c) * 2) (A r c)) ((r * w + c) * 2 + 1) (B r c)) ((r' * w + c') * 2 + 1) = (if r = r' ∧ c = c' then B r c else Rs.idx a ((r' * w + c') * 2 + 1)) := by
    intro r c r' c' a sz r0 r1 c0 c1 p0 q0 q1
    have a0 : 0 ≤ r * w := mul_nonneg r0 w0
    have a1 : 0 ≤ r' * w := mul_nonneg p0 w0
    have top : r * w + c + 1 ≤ h * w := by
      have := mul_le_mul_of_nonneg_right (show r + 1 ≤ h by omega) w0
      rw [add_mul, one_mul] at this; omega
    have iff : r * w + c = r' * w + c' ↔ r = r' ∧ c = c' := by
      constructor
      · intro e
        rcases lt_trichotomy r r' with q | q | q
        · have := mul_le_mul_of_nonneg_right (show r + 1 ≤ r' by omega) w0
          rw [add_mul, one_mul] at this; omega
        · subst q; exact ⟨rfl, by omega⟩
        · have := mul_le_mul_of_nonneg_right (show r' + 1 ≤ r by omega) w0
          rw [add_mul, one_mul] at this; omega
      · rintro ⟨rfl, rfl⟩; rfl
    constructor
    · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size, sz]; omega), if_neg (by omega), idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [sz]; omega)]
      exact if_congr (by rw [← iff]; omega) rfl rfl
    · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size, sz]; omega)]
      by_cases e : r * w + c = r' * w + c'
      · rw [if_pos (by omega), if_pos (iff.mp e)]
      · rw [if_neg (by omega), if_neg (fun q => e (iff.mpr q)), idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [sz]; omega), if_neg (by omega)]
  refine range_inv_e 0 h h0 _ s f (fun row (a : Array ℝ) => a.size = (h * w * 2).toNat ∧ ∀ r c, 0 ≤ r → r < row → 0 ≤ c → c < w → Rs.idx a ((r * w + c) * 2) = A r c ∧ Rs.idx a ((r * w + c) * 2 + 1) = B r c) _
    ⟨size, fun r c a b => by omega⟩ (fun _ x => x) ?_ hs
  intro row a t r0 r1 ⟨sz, old⟩ hf
  obtain ⟨a', e⟩ := inner row a
  rw [fg row a a' e] at hf
  cases hf
  refine range_inv_e 0 w w0 _ a' (g row) (fun col (a : Array ℝ) => a.size = (h * w * 2).toNat ∧ ∀ r c, 0 ≤ r → 0 ≤ c → c < w → (r < row ∨ (r = row ∧ c < col)) → Rs.idx a ((r * w + c) * 2) = A r c ∧ Rs.idx a ((r * w + c) * 2 + 1) = B r c)
    (fun a : Array ℝ => a.size = (h * w * 2).toNat ∧ ∀ r c, 0 ≤ r → r < row + 1 → 0 ≤ c → c < w → Rs.idx a ((r * w + c) * 2) = A r c ∧ Rs.idx a ((r * w + c) * 2 + 1) = B r c)
    ⟨sz, fun r c p q u v => old r c p (by omega) q u⟩ (fun a ⟨x, y⟩ => ⟨x, fun r c p q u v => y r c p u v (by omega)⟩) ?_ e
  intro col b t c0 c1 ⟨sb, ob⟩ hg
  rw [gs] at hg
  cases hg
  refine ⟨by simpa using sb, fun r c p q u v => ?_⟩
  have k := keep row col r c b sb r0 r1 c0 c1 p q u
  by_cases e : row = r ∧ col = c
  · rw [k.1, k.2, if_pos e, if_pos e, e.1, e.2]; exact ⟨rfl, rfl⟩
  · rw [k.1, k.2, if_neg e, if_neg e]
    exact ob r c p q u (by omega)

/-- An NTv1 file that is sound: its header has 12 records and is followed by 16 bytes for each node; `S`, `N`, `E`, `W` are its limits and `dy`, `dx` its steps in degrees, longitudes counted to the west;
the north and west limits are `rows - 1` and `cols - 1` steps from the other two. -/
structure X4File (b : Array ℤ) (S E dy dx : ℝ) (rows cols : ℤ) : Prop where
  kind : ntv1.read_i32 (α := ℝ) (Rs.slice b 8 12) = 12
  south : x4_real b 24 = S
  north : x4_real b 40 = S + (rows - 1) * dy
  east : x4_real b 56 = E
  west : x4_real b 72 = E + (cols - 1) * dx
  steps : x4_real b 88 = dy ∧ x4_real b 104 = dx ∧ 1 / 1000000 < dy ∧ 1 / 1000000 < dx
  sides : 2 ≤ rows ∧ 2 ≤ cols ∧ rows * cols ≤ 2147483647
  globe : |S| ≤ 180 ∧ |S + (rows - 1) * dy| ≤ 180 ∧ |E| ≤ 720 ∧ |E + (cols - 1) * dx| ≤ 720
  size : 192 + rows * cols * 16 ≤ b.size

theorem x4_count (n : ℤ) (n0 : 1 ≤ n) (n1 : n ≤ 2147483646) (x y i d : ℝ) (e : (x - y) * i = n - 1) : ntv1.trunc_positive (α := ℝ) (Num.abs ((x - y) * i + 0.5) + 1.0) = .ok n := by
  have a : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have b : (n : ℝ) ≤ 2147483646 := by exact_mod_cast n1
  have v : Num.abs ((x - y) * i + 0.5) + 1.0 = (n : ℝ) + 1 / 2 := by
    rw [e, num_abs, abs_of_nonneg (by norm_num; linarith)]; norm_num; ring
  rw [v]
  have fl : ⌊(n : ℝ) + 1 / 2⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
  have ti : Num.toInt ((n : ℝ) + 1 / 2) = n := by
    rw [num_toInt, if_pos (by linarith), fl]
  unfold ntv1.trunc_positive
  rw [if_neg]
  · unfold Rs.satInt
    dsimp only
    rw [ti, if_neg (by omega), if_neg (by omega)]
    rfl
  · simp only [num_isFinite, not_true, false_or, num_lt, num_gt, num_ofInt, not_or, not_lt, zero_lit]
    refine ⟨by linarith, ?_⟩
    push_cast
    linarith

theorem x4_try (w s e n rx ry : ℝ) (h1 : |w| ≤ 4 * Real.pi) (h2 : |e| ≤ 4 * Real.pi) (h3 : |n| ≤ Real.pi) (h4 : |s| ≤ Real.pi) (h5 : w < e) (h6 : s < n) (h7 : 1.0e-10 < rx) (h8 : 1.0e-10 < ry) :
    Extent.try_new Domain.Geographic w s e n rx ry = .ok ⟨true, w, s, e, n, rx, ry, 1 / rx, 1 / ry⟩ := by
  unfold Extent.try_new
  dsimp only
  rw [if_neg]
  · simp [num_div, one_lit]; rfl
  · rw [not_not]
    refine ⟨⟨⟨⟨?_, h5⟩, h6⟩, h7⟩, h8⟩
    simp only [decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, num_abs, num_mul, num_pi, num_add]
    norm_num
    exact ⟨⟨⟨h1, h2⟩, by linarith⟩, by linarith⟩

theorem x4_sub (b : Array ℤ) (lo hi i j : ℤ) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (hj : 0 ≤ j) (h : lo + j ≤ hi) : Rs.slice (Rs.slice b lo hi) i j = Rs.slice b (lo + i) (lo + j) := by
  unfold Rs.slice
  rw [Array.extract_extract]
  congr 1 <;> omega

theorem x4_load (b : Array ℤ) (S E dy dx : ℝ) (rows cols : ℤ) (F : X4File b S E dy dx rows cols) : ∃ g, ntv1.load (α := ℝ) b = .ok g ∧ g.width = cols ∧ g.height = rows ∧
    g.extent.west = -(E + (cols - 1) * dx) * (Real.pi / 180) ∧ g.extent.south = S * (Real.pi / 180) ∧ g.extent.res_x = dx * (Real.pi / 180) ∧ g.extent.res_y = dy * (Real.pi / 180) ∧ g.samples.size = (rows * cols * 2).toNat ∧
    ∀ r c, 0 ≤ r → r < rows → 0 ≤ c → c < cols → Rs.idx g.samples ((r * cols + c) * 2) = x4_real b (192 + (r * cols + (cols - 1 - c)) * 16) * ntv1.ARCSEC_TO_RAD ∧
      Rs.idx g.samples ((r * cols + c) * 2 + 1) = -x4_real b (192 + (r * cols + (cols - 1 - c)) * 16 + 8) * ntv1.ARCSEC_TO_RAD := by
  obtain ⟨kind, south, north, east, west, ⟨sy, sx, dy0, dx0⟩, ⟨r2, c2, area⟩, ⟨g1, g2, g3, g4⟩, size⟩ := F
  have p0 : (0 : ℝ) ≤ rows * cols := by exact_mod_cast mul_nonneg (show 0 ≤ rows by omega) (show 0 ≤ cols by omega)
  have u : ∀ o : ℤ, ntv1.read_f64 (α := ℝ) (Rs.slice b o (o + 8)) = x4_real b o := fun _ => rfl
  have K : (ntv1.DEG_TO_RAD : ℝ) = Real.pi / 180 := by simp only [ntv1.DEG_TO_RAD, num_div, num_pi]; norm_num
  unfold ntv1.load
  rw [if_neg (by rw [kind]; simp only [ntv1.HEADER, ne_eq, not_true, or_false, not_lt]; show (192 : ℤ) ≤ b.size; nlinarith)]
  simp only [show Rs.slice b 24 32 = Rs.slice b 24 (24 + 8) from rfl, show Rs.slice b 40 48 = Rs.slice b 40 (40 + 8) from rfl, show Rs.slice b 56 64 = Rs.slice b 56 (56 + 8) from rfl,
    show Rs.slice b 72 80 = Rs.slice b 72 (72 + 8) from rfl, show Rs.slice b 88 96 = Rs.slice b 88 (88 + 8) from rfl, show Rs.slice b 104 112 = Rs.slice b 104 (104 + 8) from rfl, u, south, north, east, west, sy, sx, K]
  have pi := Real.pi_pos
  have q0 : 0 < Real.pi / 180 := by positivity
  have cr : (1 : ℝ) ≤ cols - 1 := by have : (2 : ℝ) ≤ cols := by exact_mod_cast c2
                                     linarith
  have rr : (1 : ℝ) ≤ rows - 1 := by have : (2 : ℝ) ≤ rows := by exact_mod_cast r2
                                     linarith
  have lx : 0 < (cols - 1) * dx := mul_pos (by linarith) (by linarith)
  have ly : 0 < (rows - 1) * dy := mul_pos (by linarith) (by linarith)
  have big : ∀ x m : ℝ, |x| ≤ m → |x * (Real.pi / 180)| ≤ m * (Real.pi / 180) := fun x m h => by rw [abs_mul, abs_of_pos q0]; exact mul_le_mul_of_nonneg_right h q0.le
  have step : ∀ x : ℝ, 1 / 1000000 < x → 1.0e-10 < x * (Real.pi / 180) := fun x h => by
    have := Real.pi_gt_three
    norm_num
    nlinarith
  rw [x4_try _ _ _ _ _ _ ((big _ 720 (by rw [abs_neg]; exact g4)).trans (by linarith)) ((big _ 720 (by rw [abs_neg]; exact g3)).trans (by linarith)) ((big _ 180 g2).trans (by linarith)) ((big _ 180 g1).trans (by linarith))
    (mul_lt_mul_of_pos_right (by linarith) q0) (mul_lt_mul_of_pos_right (by linarith) q0) (step _ dx0) (step _ dy0)]
  simp only [except_bind_ok]
  rw [x4_count cols (by omega) (by nlinarith) _ _ _ dx (by field_simp; ring), x4_count rows (by omega) (by nlinarith) _ _ _ dy (by field_simp; ring)]
  simp only [except_bind_ok]
  have pr : 0 ≤ cols * rows := mul_nonneg (by omega) (by omega)
  have pc : cols * rows = rows * cols := mul_comm _ _
  have H : (ntv1.HEADER (α := ℝ)) = 192 := rfl
  have Q : (ntv1.RECORD (α := ℝ)) = 16 := rfl
  have ck : ∀ x : ℤ, 0 ≤ x → x ≤ 2 ^ 64 - 1 → Rs.checkedI 0 (2 ^ 64 - 1) x = some x := fun x a b => by unfold Rs.checkedI; rw [if_pos ⟨a, b⟩]
  rw [if_neg (by rw [pc]; omega), if_pos ⟨by omega, by nlinarith⟩, if_pos ⟨by omega, by nlinarith⟩]
  simp only [Except.mapError, except_bind_ok, H, Q]
  rw [ck _ pr (by omega)]
  simp only [Rs.okOr, except_bind_ok]
  rw [ck _ (by omega) (by omega)]
  simp only [except_bind_ok]
  rw [ck _ (by omega) (by omega)]
  simp only [except_bind_ok]
  rw [if_neg (by show ¬ (b.size : ℤ) < _; omega)]
  generalize hf : (fun (row : ℤ) (a : Array ℝ) => _) = f
  obtain ⟨a, run, sz, val⟩ := x4_fill cols rows (by omega) (by omega)
    (fun row col => ntv1.f32_from_f64 (ntv1.read_f64 (Rs.slice (Rs.slice b 192 (192 + cols * rows * 16)) ((row * cols + (cols - 1 - col)) * 16) ((row * cols + (cols - 1 - col)) * 16 + 8)) * ntv1.ARCSEC_TO_RAD))
    (fun row col => ntv1.f32_from_f64 (-ntv1.read_f64 (Rs.slice (Rs.slice b 192 (192 + cols * rows * 16)) ((row * cols + (cols - 1 - col)) * 16 + 8) ((row * cols + (cols - 1 - col)) * 16 + 16)) * ntv1.ARCSEC_TO_RAD))
    (Array.replicate (cols * rows * 2).toNat 0.0) (by rw [Array.size_replicate, pc]) f _ (by
      intro r s s' e
      rw [← hf]
      dsimp only
      refine (congrArg (· >>= _) e).trans ?_
      rfl) (fun r c s => rfl)
  rw [run]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sz, fun r c r0 r1 k0 k1 => ?_⟩
  have a0 : 0 ≤ r * cols := mul_nonneg r0 (by omega)
  have a1 : r * cols + cols ≤ cols * rows := by
    have := mul_le_mul_of_nonneg_right (show r + 1 ≤ rows by omega) (show 0 ≤ cols by omega)
    rw [add_mul, one_mul] at this; rw [pc]; exact this
  have v := val r c r0 r1 k0 k1
  dsimp only at v ⊢
  rw [v.1, v.2, x4_sub _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), x4_sub _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  have e1 : ∀ o : ℤ, 192 + (o * 16 + 8) = 192 + o * 16 + 8 := fun o => by ring
  have e2 : ∀ o : ℤ, 192 + (o * 16 + 16) = 192 + o * 16 + 8 + 8 := fun o => by ring
  rw [e1, e2]
  exact ⟨rfl, rfl⟩

/-- An NTv1 file on the ground: a sound file is accepted, and its record number `row * cols + col` is the shift at the latitude `S + row dy` and the longitude `E + col dx` west, the record giving first the shift to
the north and then the shift to the west, in seconds of arc. -/
theorem x4_record (b : Array ℤ) (S E dy dx : ℝ) (rows cols : ℤ) (F : X4File b S E dy dx rows cols) : ∃ g, ntv1.load (α := ℝ) b = .ok g ∧ g.height = rows ∧ g.width = cols ∧ ∀ row col : ℤ, 0 ≤ row → row < rows → 0 ≤ col → col < cols →
    h_interpolate (x4_made g) (-(E + col * dx) * (Real.pi / 180) - g.extent.west) ((S + row * dy) * (Real.pi / 180) - g.extent.south) =
      some (-x4_real b (192 + 16 * (row * cols + col) + 8) * (Real.pi / 180 / 3600), x4_real b (192 + 16 * (row * cols + col)) * (Real.pi / 180 / 3600)) := by
  obtain ⟨g, ok, gw, gh, ew, es, erx, ery, size, nodes⟩ := x4_load b S E dy dx rows cols F
  refine ⟨g, ok, gh, gw, fun row col r0 r1 c0 c1 => ?_⟩
  obtain ⟨-, -, -, -, -, ⟨-, -, dy0, dx0⟩, ⟨r2, c2, area⟩, -, -⟩ := F
  subst gw gh
  have q0 : 0 < Real.pi / 180 := by have := Real.pi_pos; positivity
  have w1 : g.width ≤ 2147483647 := by nlinarith
  have h1 : g.height ≤ 2147483647 := by nlinarith
  have sx : 0 < g.extent.res_x := by rw [erx]; exact mul_pos (by linarith) q0
  have sy : 0 < g.extent.res_y := by rw [ery]; exact mul_pos (by linarith) q0
  have ex : -(E + col * dx) * (Real.pi / 180) - g.extent.west = ((g.width - 1 - col : ℤ) : ℝ) * g.extent.res_x := by rw [ew, erx]; push_cast; ring
  have ey : (S + row * dy) * (Real.pi / 180) - g.extent.south = (row : ℝ) * g.extent.res_y := by rw [es, ery]; ring
  rw [ex, ey]
  have bound : ∀ (i n : ℤ) (q : ℝ), 0 < q → 0 ≤ i → i < n → 0 ≤ (i : ℝ) * q ∧ (i : ℝ) * q ≤ (n - 1) * q := by
    intro i n q q0 i0 i1
    have a : (0 : ℝ) ≤ i := by exact_mod_cast i0
    have b : (i : ℝ) ≤ n - 1 := by exact_mod_cast (show i ≤ n - 1 by omega)
    exact ⟨mul_nonneg a q0.le, mul_le_mul_of_nonneg_right b q0.le⟩
  have bx := bound (g.width - 1 - col) g.width _ sx (by omega) (by omega)
  have by' := bound row g.height _ sy r0 r1
  have field := x4_h_field (x4_made g) (fun i j => Rs.idx g.samples ((j * g.width + i) * 2 + 1)) (fun i j => Rs.idx g.samples ((j * g.width + i) * 2)) (((g.width - 1 - col : ℤ) : ℝ) * g.extent.res_x, (row : ℝ) * g.extent.res_y)
    ⟨c2, w1⟩ ⟨r2, h1⟩ sx sy (fun i j i0 i1 j0 j1 => x4_made_corner g size w1 h1 i j i0 i1 j0 j1) bx.1 bx.2 by'.1 by'.2
  refine field.trans ?_
  have cl : ∀ n i : ℤ, 0 ≤ i → i < n → x4_clamp n i = i := fun n i a b => by unfold x4_clamp; omega
  unfold x4_shift
  dsimp only
  rw [show (x4_made g).extent = g.extent from rfl, show (x4_made g).width = g.width from rfl, show (x4_made g).height = g.height from rfl, mul_div_cancel_right₀ _ sx.ne', mul_div_cancel_right₀ _ sy.ne',
    x4_sheet_node, x4_sheet_node, cl g.width (g.width - 1 - col) (by omega) (by omega), cl g.height row r0 r1]
  have n := nodes row (g.width - 1 - col) r0 r1 (by omega) (by omega)
  have K : (ntv1.ARCSEC_TO_RAD : ℝ) = Real.pi / 180 / 3600 := by simp only [ntv1.ARCSEC_TO_RAD, num_div, num_pi]; norm_num
  rw [n.1, n.2, K, show g.width - 1 - (g.width - 1 - col) = col by ring, mul_comm (row * g.width + col) 16]

end ProjModel.X4Ntv1
