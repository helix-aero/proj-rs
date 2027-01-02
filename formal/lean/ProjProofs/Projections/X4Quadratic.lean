import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # The biquadratic interpolation over a whole grid -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Quadratic

open Gen.projections.gridshift LotC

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



/-- A window of three nodes for the place `X` of a row of `w` nodes: it starts at `i`, inside the row, and `X` is at `t` from its start. -/
def X4Window (w : ℤ) (X : ℝ) (i : ℤ) (t : ℝ) : Prop := 0 ≤ i ∧ i + 2 < w ∧ X = i + t ∧ 0 ≤ t ∧ t ≤ 2

theorem x4_window (w : ℤ) (X : ℝ) (w3 : 3 ≤ w) (hw : w ≤ 2147483647) (X0 : 0 ≤ X) (X1 : X ≤ w - 1) :
    ∃ i : ℤ, ∃ t : ℝ, snap_index (floor_i32 X) (X - (floor_i32 X : ℝ)) w = some (i, t) ∧ (0 ≤ i ∧ i + 1 < w) ∧
      X4Window w X (if (t ≤ 0.5 ∧ i > 0) ∨ i + 2 = w then i - 1 else i) (if (t ≤ 0.5 ∧ i > 0) ∨ i + 2 = w then t + 1.0 else t) := by
  obtain ⟨j, j0, j1, jl, jh⟩ : ∃ i : ℤ, 0 ≤ i ∧ i + 1 < w ∧ (i : ℝ) ≤ X ∧ X ≤ i + 1 := by
    have f0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
    by_cases c : ⌊X⌋ + 1 < w
    · exact ⟨⌊X⌋, f0, c, Int.floor_le X, (Int.lt_floor_add_one X).le⟩
    · have a : (w : ℝ) - 1 ≤ ⌊X⌋ := by exact_mod_cast (show w - 1 ≤ ⌊X⌋ by omega)
      have b := Int.floor_le X
      exact ⟨w - 2, by omega, by omega, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨i, t, h, c⟩ := x4_axis j w X j0 j1 hw jl jh
  have p : 0 ≤ i ∧ i + 1 < w ∧ X = i + t ∧ 0 ≤ t ∧ t ≤ 1 := by
    rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl, e, k⟩
    · exact ⟨j0, j1, by ring, by linarith, by linarith⟩
    · exact ⟨by omega, by omega, by rw [e]; push_cast; ring, le_refl _, zero_le_one⟩
  obtain ⟨i0, i1, e, t0, t1⟩ := p
  refine ⟨i, t, h, ⟨i0, i1⟩, ?_⟩
  unfold X4Window
  split_ifs with d
  · refine ⟨?_, by omega, by rw [e]; push_cast; norm_num, by norm_num; linarith, by norm_num; linarith⟩
    rcases d with d | d <;> omega
  · rw [not_or] at d
    exact ⟨i0, by have := d.2; omega, e, t0, by linarith⟩

/-- The value at `t`, `u` of the window of nine nodes that starts at `(i, j)`: a parabola along each of the three rows, then one across. -/
noncomputable def x4_nine (v : ℤ → ℤ → ℝ) (i j : ℤ) (t u : ℝ) : ℝ :=
  quadratic u (quadratic t (v i j) (v (i + 1) j) (v (i + 2) j)) (quadratic t (v i (j + 1)) (v (i + 1) (j + 1)) (v (i + 2) (j + 1)))
    (quadratic t (v i (j + 2)) (v (i + 1) (j + 2)) (v (i + 2) (j + 2)))

theorem x4_three (i : ℤ) : Rs.rangeI i (i + 3) = #[i, i + 1, i + 2] := by
  rw [rangeI_cons _ _ (by omega), rangeI_cons _ _ (by omega), rangeI_cons _ _ (by omega), rangeI_nil _ _ (by omega)]
  simp [add_assoc]

theorem x4_rows (node : Node ℝ) (sample : ℤ) (v : ℤ → ℤ → ℝ) (i j : ℤ) (t u : ℝ) (h : ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 2 → sample_raw node sample a b = some (v a b)) :
    ((forIn (Rs.rangeI 0 (Rs.imin (Int.ofNat (Array.replicate (Int.toNat 3) (0.0 : ℝ)).size) (Int.ofNat (Rs.rangeI j (j + 3)).size))) (Array.replicate (Int.toNat 3) (0.0 : ℝ)) fun k s =>
        (sample_raw node sample i (Rs.idx (Rs.rangeI j (j + 3)) k)).bind fun a => (sample_raw node sample (i + 1) (Rs.idx (Rs.rangeI j (j + 3)) k)).bind fun b =>
          (sample_raw node sample (i + 2) (Rs.idx (Rs.rangeI j (j + 3)) k)).bind fun c => pure (ForInStep.yield (Rs.setIdx s k (quadratic t a b c)))) : Option (Array ℝ)).bind
      (fun a => some (quadratic u (Rs.idx a 0) (Rs.idx a 1) (Rs.idx a 2))) = some (x4_nine v i j t u) := by
  have z : Rs.rangeI 0 (Rs.imin (Int.ofNat (Array.replicate (Int.toNat 3) (0.0 : ℝ)).size) (Int.ofNat (Rs.rangeI j (j + 3)).size)) = #[0, 1, 2] := by
    rw [x4_three]; exact x4_three 0
  rw [z, x4_three]
  have k0 : Rs.idx #[j, j + 1, j + 2] 0 = j := rfl
  have k1 : Rs.idx #[j, j + 1, j + 2] 1 = j + 1 := rfl
  have k2 : Rs.idx #[j, j + 1, j + 2] 2 = j + 2 := rfl
  have r : ∀ b, j ≤ b → b ≤ j + 2 → sample_raw node sample i b = some (v i b) ∧ sample_raw node sample (i + 1) b = some (v (i + 1) b) ∧ sample_raw node sample (i + 2) b = some (v (i + 2) b) :=
    fun b b0 b1 => ⟨h _ _ (by omega) (by omega) b0 b1, h _ _ (by omega) (by omega) b0 b1, h _ _ (by omega) (by omega) b0 b1⟩
  obtain ⟨a0, a1, a2⟩ := r j (by omega) (by omega)
  obtain ⟨b0, b1, b2⟩ := r (j + 1) (by omega) (by omega)
  obtain ⟨c0, c1, c2⟩ := r (j + 2) (by omega) (by omega)
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, k0, k1, k2, a0, a1, a2, b0, b1, b2, c0, c1, c2, Option.bind_some, Option.bind_eq_bind, Option.pure_def]
  rfl

/-- The biquadratic interpolation over the whole rectangle of a grid of at least 3 x 3 nodes that all hold data: every band is read in one and the same
window of nine nodes inside the grid, that holds the point. -/
theorem x4_whole (set : GridSet ℝ) (id : ℤ) (x y : ℝ) (plan : Plan) (v : ℤ → ℤ → ℤ → ℝ) (node : Node ℝ) (hnode : Rs.idx set.nodes id = node) (bi : plan.bilinear = false)
    (hw : 3 ≤ node.width ∧ node.width ≤ 2147483647) (hh : 3 ≤ node.height ∧ node.height ≤ 2147483647)
    (data : ∀ s i j : ℤ, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → sample_raw node s i j = some (v s i j))
    (x0 : 0 ≤ (x - node.extent.west) * node.extent.inv_x) (x1 : (x - node.extent.west) * node.extent.inv_x ≤ node.width - 1)
    (y0 : 0 ≤ (y - node.extent.south) * node.extent.inv_y) (y1 : (y - node.extent.south) * node.extent.inv_y ≤ node.height - 1) :
    ∃ i j : ℤ, ∃ t u : ℝ, X4Window node.width ((x - node.extent.west) * node.extent.inv_x) i t ∧ X4Window node.height ((y - node.extent.south) * node.extent.inv_y) j u ∧
      g_interpolate set id (x, y) plan = g_shift plan fun s => some (x4_nine (v s) i j t u) := by
  obtain ⟨i, t, h1, a, wx⟩ := x4_window node.width _ hw.1 hw.2 x0 x1
  obtain ⟨j, u, h2, b, wy⟩ := x4_window node.height _ hh.1 hh.2 y0 y1
  refine ⟨_, _, _, _, wx, wy, ?_⟩
  unfold g_interpolate
  simp only [hnode, num_sub, num_mul, num_ofInt, h1, h2, Option.bind_eq_bind, Option.bind_some, bi, Bool.false_eq_true, if_false]
  have full : ∀ s, ((Rs.rangeI j (j + 1 + 1)).all fun a => (Rs.rangeI i (i + 1 + 1)).all fun a_1 => (sample_raw node s a_1 a).isSome) = true := by
    intro s
    have two : ∀ k : ℤ, Rs.rangeI k (k + 1 + 1) = #[k, k + 1] := fun k => by
      rw [rangeI_cons _ _ (by omega), rangeI_cons _ _ (by omega), rangeI_nil _ _ (by omega)]; simp
    simp [two, data s i j a.1 (by omega) b.1 (by omega), data s (i + 1) j (by omega) a.2 b.1 (by omega), data s i (j + 1) a.1 (by omega) (by omega) b.2,
      data s (i + 1) (j + 1) (by omega) a.2 (by omega) b.2]
  have cell : ∀ (i j : ℤ) (t u : ℝ), 0 ≤ i → i + 2 < node.width → 0 ≤ j → j + 2 < node.height → ∀ s a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 2 → sample_raw node s a b = some (v s a b) :=
    fun i j t u i0 i1 j0 j1 s a b a0 a1 b0 b1 => data s a b (by omega) (by omega) (by omega) (by omega)
  obtain ⟨wi0, wi1, -⟩ := wx
  obtain ⟨wj0, wj1, -⟩ := wy
  split
  · rw [if_neg (not_not.mpr (full _))]
    split_ifs at wi0 wi1 wj0 wj1 ⊢ <;> exact congrArg (g_shift plan) (funext fun s => x4_rows node s (v s) _ _ _ _ (cell _ _ t u wi0 wi1 wj0 wj1 s))
  · split_ifs at wi0 wi1 wj0 wj1 ⊢ <;> exact congrArg (g_shift plan) (funext fun s => x4_rows node s (v s) _ _ _ _ (cell _ _ t u wi0 wi1 wj0 wj1 s))

theorem x4_parabola (t a b c : ℝ) : quadratic t a b c = a + t * (b - a) + t * (t - 1) / 2 * (c - 2 * b + a) := by
  simp only [quadratic, num_add, num_sub, num_mul]; norm_num; ring

/-- A field that is a parabola along each axis: `Σ q m n x^m y^n` for `m` and `n` up to 2. -/
noncomputable def x4_field (q : Fin 3 → Fin 3 → ℝ) (X Y : ℝ) : ℝ := ∑ m, ∑ n, q m n * X ^ (m : ℕ) * Y ^ (n : ℕ)

/-- A grid made from such a field gives the field back at every point of its rectangle, whichever window of nodes is taken. -/
theorem x4_exact (set : GridSet ℝ) (id : ℤ) (x y : ℝ) (plan : Plan) (q : ℤ → Fin 3 → Fin 3 → ℝ) (node : Node ℝ) (hnode : Rs.idx set.nodes id = node) (bi : plan.bilinear = false)
    (hw : 3 ≤ node.width ∧ node.width ≤ 2147483647) (hh : 3 ≤ node.height ∧ node.height ≤ 2147483647)
    (data : ∀ s i j : ℤ, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → sample_raw node s i j = some (x4_field (q s) i j))
    (x0 : 0 ≤ (x - node.extent.west) * node.extent.inv_x) (x1 : (x - node.extent.west) * node.extent.inv_x ≤ node.width - 1)
    (y0 : 0 ≤ (y - node.extent.south) * node.extent.inv_y) (y1 : (y - node.extent.south) * node.extent.inv_y ≤ node.height - 1) :
    g_interpolate set id (x, y) plan = g_shift plan fun s => some (x4_field (q s) ((x - node.extent.west) * node.extent.inv_x) ((y - node.extent.south) * node.extent.inv_y)) := by
  obtain ⟨i, j, t, u, ⟨-, -, e1, -⟩, ⟨-, -, e2, -⟩, h⟩ := x4_whole set id x y plan (fun s i j => x4_field (q s) i j) node hnode bi hw hh data x0 x1 y0 y1
  rw [h, e1, e2]
  refine congrArg (g_shift plan) (funext fun s => congrArg some ?_)
  unfold x4_nine x4_field
  simp only [x4_parabola, Fin.sum_univ_three]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  ring

/-- At a node of the grid, the last row and column included, every band has the value of the node. -/
theorem x4_node (set : GridSet ℝ) (id : ℤ) (x y : ℝ) (plan : Plan) (v : ℤ → ℤ → ℤ → ℝ) (node : Node ℝ) (hnode : Rs.idx set.nodes id = node) (bi : plan.bilinear = false)
    (hw : 3 ≤ node.width ∧ node.width ≤ 2147483647) (hh : 3 ≤ node.height ∧ node.height ≤ 2147483647)
    (data : ∀ s i j : ℤ, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → sample_raw node s i j = some (v s i j))
    (k l : ℤ) (k0 : 0 ≤ k ∧ k < node.width) (l0 : 0 ≤ l ∧ l < node.height) (hx : (x - node.extent.west) * node.extent.inv_x = k) (hy : (y - node.extent.south) * node.extent.inv_y = l) :
    g_interpolate set id (x, y) plan = g_shift plan fun s => some (v s k l) := by
  have c : ∀ a b : ℤ, 0 ≤ a → a < b → (0 : ℝ) ≤ a ∧ (a : ℝ) ≤ b - 1 := fun a b h0 h1 => ⟨by exact_mod_cast h0, by exact_mod_cast (show a ≤ b - 1 by omega)⟩
  obtain ⟨i, j, t, u, ⟨-, -, e1, t0, t2⟩, ⟨-, -, e2, u0, u2⟩, h⟩ := x4_whole set id x y plan v node hnode bi hw hh data (hx ▸ (c k _ k0.1 k0.2).1) (hx ▸ (c k _ k0.1 k0.2).2)
    (hy ▸ (c l _ l0.1 l0.2).1) (hy ▸ (c l _ l0.1 l0.2).2)
  rw [h]
  refine congrArg (g_shift plan) (funext fun s => congrArg some ?_)
  rw [hx] at e1
  rw [hy] at e2
  have three : ∀ (a b : ℤ) (r : ℝ), (a : ℝ) = b + r → 0 ≤ r → r ≤ 2 → (r = 0 ∧ a = b) ∨ (r = 1 ∧ a = b + 1) ∨ (r = 2 ∧ a = b + 2) := by
    intro a b r e r0 r2
    have h : r = ((a - b : ℤ) : ℝ) := by push_cast; linarith
    rw [h] at r0 r2 ⊢
    have r0 : 0 ≤ a - b := by exact_mod_cast r0
    have r2 : a - b ≤ 2 := by exact_mod_cast r2
    rcases (show a - b = 0 ∨ a - b = 1 ∨ a - b = 2 by omega) with e | e | e
    · exact .inl ⟨by rw [e]; norm_num, by omega⟩
    · exact .inr (.inl ⟨by rw [e]; norm_num, by omega⟩)
    · exact .inr (.inr ⟨by rw [e]; norm_num, by omega⟩)
  unfold x4_nine
  simp only [x4_parabola]
  rcases three k i t e1 t0 t2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases three l j u e2 u0 u2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

end ProjModel.X4Quadratic
