import ProjProofs.Projections.Gridshift
import ProjProofs.Projections.GridSample
import ProjModel.Gen.projections.gridshift.s06

/-! # `hgridshift` inverse on a contracting grid: it answers, and the answer goes forward to the point -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The sum of the absolute values of the two components. -/
def GridInv.len (x y : ℝ × ℝ) : ℝ := |x.1 - y.1| + |x.2 - y.2|

open GridInv

/-- The loop body of the inverse, on a single grid, run from a guess whose miss is small enough for the rounds left. -/
private theorem loop_ok {ε β : Type} (s : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (T : ℝ × ℝ) (L A : ℝ) (L0 : 0 ≤ L)
    (hD : ∀ g ∈ D, (T.1 - (s g).1, T.2 - (s g).2) ∈ D)
    (hL : ∀ g ∈ D, ∀ g' ∈ D, len (s g) (s g') ≤ L * len g g') (small : L ^ 9 * A ≤ 1e-12)
    (mk : ℝ × ℝ → ℤ → β) (f : ℕ → β → Except ε (ForInStep β))
    (hf : ∀ a (g : ℝ × ℝ) (m : ℤ), g ∈ D → 0 < m → f a (mk g m) =
      if (g.1 + (s g).1 - T.1) * (g.1 + (s g).1 - T.1) + (g.2 + (s g).2 - T.2) * (g.2 + (s g).2 - T.2) ≤ 1e-12 * 1e-12
      then .ok (.done (mk (T.1 - (s g).1, T.2 - (s g).2) (m - 1)))
      else .ok (.yield (mk (T.1 - (s g).1, T.2 - (s g).2) (m - 1)))) :
    ∀ (k : ℕ) (l : List ℕ) (g : ℝ × ℝ), k < 9 → k < l.length → g ∈ D →
      len (g.1 + (s g).1, g.2 + (s g).2) T ≤ L ^ (9 - k) * A →
      ∃ g₀ ∈ D, ∃ m : ℤ, 0 < m ∧ |g₀.1 + (s g₀).1 - T.1| ≤ 1e-12 ∧ |g₀.2 + (s g₀).2 - T.2| ≤ 1e-12 ∧
        forIn l (mk g ((k : ℤ) + 2)) f = .ok (mk (T.1 - (s g₀).1, T.2 - (s g₀).2) m) := by
  intro k
  induction k with
  | zero =>
    intro l g _ hl hg hb
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_length_pos hl
    have hb' : len (g.1 + (s g).1, g.2 + (s g).2) T ≤ 1e-12 := le_trans hb small
    unfold len at hb'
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
      have e1 : len (T.1 - (s g).1, T.2 - (s g).2) g = len (g.1 + (s g).1, g.2 + (s g).2) T := by
        simp only [len]
        rw [abs_sub_comm (g.1 + (s g).1), abs_sub_comm (g.2 + (s g).2)]
        congr 2 <;> ring
      have e2 : len ((T.1 - (s g).1) + (s (T.1 - (s g).1, T.2 - (s g).2)).1,
          (T.2 - (s g).2) + (s (T.1 - (s g).1, T.2 - (s g).2)).2) T
          = len (s (T.1 - (s g).1, T.2 - (s g).2)) (s g) := by
        simp only [len]
        congr 2 <;> ring
      have hb' : len ((T.1 - (s g).1) + (s (T.1 - (s g).1, T.2 - (s g).2)).1,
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

/-- `hgridshift` inverse on one grid. `s` is the shift the grid gives on a region `D` that the iteration does not leave,
`L` its Lipschitz constant there, `a` the shift at the point. If `L ^ 9 * |a| ≤ 1e-12` rad, the inverse answers with a
point of the region whose shift takes it back to the point within `2e-12 * L` rad (sum of both components). -/
theorem GridInv.inverse_converges (self : Horizontal ℝ) (sets : Array (GridSet ℝ)) (c c' : engine.Coord ℝ)
    (set : GridSet ℝ) (id : ℤ) (T a : ℝ × ℝ) (s : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (L : ℝ) (L0 : 0 ≤ L)
    (hn : sets.all (fun s => s.null) = false) (he : sets.isEmpty = false)
    (hc : enter self.prepare .Inverse c = .ok c') (hf : find_horizontal sets c'.x c'.y = some (.At set id))
    (hz : h_normalize (Rs.idx set.nodes id).extent c'.x c'.y = T)
    (hs : ∀ g ∈ D, h_interpolate (Rs.idx set.nodes id) g.1 g.2 = some (s g))
    (hT : T ∈ D) (ha : s T = a) (hD : ∀ g ∈ D, (T.1 - (s g).1, T.2 - (s g).2) ∈ D)
    (h0 : (T.1 - a.1, T.2 - a.2) ∈ D)
    (hL : ∀ g ∈ D, ∀ g' ∈ D, len (s g) (s g') ≤ L * len g g')
    (small : L ^ 9 * (|a.1| + |a.2|) ≤ 1e-12) :
    ∃ g ∈ D, self.apply sets c .Inverse = .ok (⟨angle.adjlon (g.1 + (Rs.idx set.nodes id).extent.west),
        g.2 + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : engine.Coord ℝ) ∧
      len (g.1 + (s g).1, g.2 + (s g).2) T ≤ 2e-12 * L := by
  unfold Horizontal.apply
  dsimp only
  rw [if_neg (by simp [hn]), hc]
  simp only [except_bind_ok, he, Bool.false_eq_true, if_false, hf, not_true, hz]
  have hsT : h_interpolate (Rs.idx set.nodes id) T.1 T.2 = some (a.1, a.2) := by rw [hs T hT, ha]
  rw [hsT]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have first : len ((T.1 - a.1) + (s (T.1 - a.1, T.2 - a.2)).1, (T.2 - a.2) + (s (T.1 - a.1, T.2 - a.2)).2) T
      ≤ L ^ (9 - 8) * (|a.1| + |a.2|) := by
    have e2 : len ((T.1 - a.1) + (s (T.1 - a.1, T.2 - a.2)).1, (T.2 - a.2) + (s (T.1 - a.1, T.2 - a.2)).2) T
        = len (s (T.1 - a.1, T.2 - a.2)) (s T) := by
      simp only [len, ha]
      congr 2 <;> ring
    have e3 : len (T.1 - a.1, T.2 - a.2) T = |a.1| + |a.2| := by
      simp only [len]
      rw [← abs_neg a.1, ← abs_neg a.2]
      congr 2 <;> ring
    rw [e2]
    simpa [e3] using hL _ h0 T hT
  have key : ∀ (f : ℕ → GridSet ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℤ →
        Except engine.TransformError (ForInStep (GridSet ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℤ)))
      (K : GridSet ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℤ → Except engine.TransformError (engine.Coord ℝ)),
      (∀ i (g : ℝ × ℝ) (m : ℤ), g ∈ D → 0 < m → f i (set, id, T.1, T.2, g.1, g.2, m) =
        if (g.1 + (s g).1 - T.1) * (g.1 + (s g).1 - T.1) + (g.2 + (s g).2 - T.2) * (g.2 + (s g).2 - T.2)
            ≤ 1e-12 * 1e-12
        then .ok (.done (set, id, T.1, T.2, T.1 - (s g).1, T.2 - (s g).2, m - 1))
        else .ok (.yield (set, id, T.1, T.2, T.1 - (s g).1, T.2 - (s g).2, m - 1))) →
      (∀ g : ℝ × ℝ, ∀ m : ℤ, 0 < m → K (set, id, T.1, T.2, g.1, g.2, m) =
        .ok (⟨angle.adjlon (g.1 + (Rs.idx set.nodes id).extent.west),
          g.2 + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : engine.Coord ℝ)) →
      ∃ g ∈ D, (forIn (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step)
            (set, id, T.1, T.2, T.1 - a.1, T.2 - a.2, (MAX_ITER (α := ℝ))) f >>= K) =
          .ok (⟨angle.adjlon (g.1 + (Rs.idx set.nodes id).extent.west),
            g.2 + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : engine.Coord ℝ) ∧
        len (g.1 + (s g).1, g.2 + (s g).2) T ≤ 2e-12 * L := by
    intro f K hf' hK
    obtain ⟨g₀, g0D, m, mp, r1, r2, hrun⟩ := loop_ok (ε := engine.TransformError) s D T L (|a.1| + |a.2|) L0 hD hL small
      (fun g m => (set, id, T.1, T.2, g.1, g.2, m)) f hf' 8
      (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) (T.1 - a.1, T.2 - a.2)
      (by norm_num) (by simp [Std.Legacy.Range.size, Rs.loopFuel]) h0 first
    have ten : (MAX_ITER (α := ℝ)) = ((8 : ℕ) : ℤ) + 2 := by simp [MAX_ITER]
    refine ⟨_, hD g₀ g0D, ?_, ?_⟩
    · rw [ten, hrun]
      exact hK (T.1 - (s g₀).1, T.2 - (s g₀).2) m mp
    have e2 : len ((T.1 - (s g₀).1) + (s (T.1 - (s g₀).1, T.2 - (s g₀).2)).1,
        (T.2 - (s g₀).2) + (s (T.1 - (s g₀).1, T.2 - (s g₀).2)).2) T
        = len (s (T.1 - (s g₀).1, T.2 - (s g₀).2)) (s g₀) := by
      simp only [len]
      congr 2 <;> ring
    have e1 : len (T.1 - (s g₀).1, T.2 - (s g₀).2) g₀ = |g₀.1 + (s g₀).1 - T.1| + |g₀.2 + (s g₀).2 - T.2| := by
      simp only [len]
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

/-! ## The same from the node values of one cell -/

/-- The bilinear shift of the cell `(i, j)` with node values `u` (longitude) and `v` (latitude), at the offsets `g`
from the south-west node of the grid, `rx` by `ry` being the steps. -/
noncomputable def GridInv.shift (u v : ℤ → ℤ → ℝ) (i j : ℤ) (rx ry : ℝ) (g : ℝ × ℝ) : ℝ × ℝ :=
  (bilinear (g.1 / rx - i) (g.2 / ry - j) (u i j) (u (i + 1) j) (u i (j + 1)) (u (i + 1) (j + 1)),
   bilinear (g.1 / rx - i) (g.2 / ry - j) (v i j) (v (i + 1) j) (v i (j + 1)) (v (i + 1) (j + 1)))

private theorem bil_lip (x y x' y' a b c d p q : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 1) (x0 : 0 ≤ x') (x1 : x' ≤ 1)
    (h1 : |b - a| ≤ p) (h2 : |d - c| ≤ p) (h3 : |c - a| ≤ q) (h4 : |d - b| ≤ q) :
    |bilinear x y a b c d - bilinear x' y' a b c d| ≤ p * |x - x'| + q * |y - y'| := by
  have e : bilinear x y a b c d - bilinear x' y' a b c d
      = (x - x') * ((1 - y) * (b - a) + y * (d - c)) + (y - y') * ((1 - x') * (c - a) + x' * (d - b)) := by
    simp only [bilinear, id_run, id_pure, num_sub, num_mul, num_add, one_lit]
    ring
  have mix : ∀ t m n k : ℝ, 0 ≤ t → t ≤ 1 → |m| ≤ k → |n| ≤ k → |(1 - t) * m + t * n| ≤ k := by
    intro t m n k t0 t1 hm hn
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg t0]
    nlinarith
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, mul_comm p, mul_comm q]
  exact add_le_add (mul_le_mul_of_nonneg_left (mix y _ _ p y0 y1 h1 h2) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (mix x' _ _ q x0 x1 h3 h4) (abs_nonneg _))

private theorem in_cell (node : Node ℝ) (u v : ℤ → ℤ → ℝ) (i j : ℤ) (g : ℝ × ℝ)
    (hw : node.width ≤ 2147483647) (hh : node.height ≤ 2147483647) (hx : 0 < node.extent.res_x)
    (hy : 0 < node.extent.res_y)
    (nodes : ∀ k l : ℤ, (k = i ∨ k = i + 1) → (l = j ∨ l = j + 1) → h_corner node k l = some (u k l, v k l))
    (i0 : 0 ≤ i) (i1 : i + 1 < node.width) (j0 : 0 ≤ j) (j1 : j + 1 < node.height)
    (ex : (i : ℝ) * node.extent.res_x ≤ g.1) (ex' : g.1 < (i + 1) * node.extent.res_x)
    (ny : (j : ℝ) * node.extent.res_y ≤ g.2) (ny' : g.2 < (j + 1) * node.extent.res_y) :
    h_interpolate node g.1 g.2 = some (GridInv.shift u v i j node.extent.res_x node.extent.res_y g) := by
  have idx : ∀ (k w : ℤ) (X : ℝ), 0 ≤ k → k + 1 < w → w ≤ 2147483647 → (k : ℝ) ≤ X → X < k + 1 → floor_i32 X = k := by
    intro k w X k0 k1 kw lo hi
    have a : (0 : ℝ) ≤ k := by exact_mod_cast k0
    have b : (k : ℝ) + 2 ≤ 2147483647 := by exact_mod_cast (show k + 2 ≤ 2147483647 by omega)
    rw [floor_i32_spec X (le_trans a lo) (by linarith)]
    exact Int.floor_eq_iff.mpr ⟨lo, hi⟩
  have fx := idx i node.width (g.1 / node.extent.res_x) i0 i1 hw ((le_div_iff₀ hx).mpr ex) ((div_lt_iff₀ hx).mpr ex')
  have fy := idx j node.height (g.2 / node.extent.res_y) j0 j1 hh ((le_div_iff₀ hy).mpr ny) ((div_lt_iff₀ hy).mpr ny')
  unfold h_interpolate
  simp only [num_div, fx, fy, num_ofInt, num_sub, snap_index_inside _ _ _ i0 i1, snap_index_inside _ _ _ j0 j1,
    Option.bind_eq_bind, Option.bind_some, nodes i j (Or.inl rfl) (Or.inl rfl),
    nodes (i + 1) j (Or.inr rfl) (Or.inl rfl), nodes i (j + 1) (Or.inl rfl) (Or.inr rfl),
    nodes (i + 1) (j + 1) (Or.inr rfl) (Or.inr rfl), num_add, num_mul, one_lit, Option.some.injEq, Prod.mk.injEq,
    GridInv.shift, bilinear, id_run, id_pure]

/-- A contracting cell. Neighbouring nodes differ by at most `px`, `qx` (longitude, latitude shift) eastwards and `py`,
`qy` northwards, with `px + qx ≤ L * res_x` and `py + qy ≤ L * res_y`. The diamond of radius `ρ` around the point `T`
stays in the cell, and `|a| + L * ρ ≤ ρ` for the shift `a` at the point. If `L ^ 9 * |a| ≤ 1e-12`, the inverse
answers, within `ρ` of the point, with a point whose shift takes it back within `2e-12 * L` rad. -/
theorem GridInv.inverse_converges_in_cell (self : Horizontal ℝ) (sets : Array (GridSet ℝ)) (c c' : engine.Coord ℝ)
    (set : GridSet ℝ) (id i j : ℤ) (T : ℝ × ℝ) (u v : ℤ → ℤ → ℝ) (rx ry L ρ px qx py qy : ℝ) (node : Node ℝ)
    (hnode : Rs.idx set.nodes id = node) (hrx : node.extent.res_x = rx) (hry : node.extent.res_y = ry)
    (hn : sets.all (fun s => s.null) = false) (he : sets.isEmpty = false)
    (hc : enter self.prepare .Inverse c = .ok c') (hf : find_horizontal sets c'.x c'.y = some (.At set id))
    (hz : h_normalize node.extent c'.x c'.y = T)
    (hw : node.width ≤ 2147483647) (hh : node.height ≤ 2147483647) (x0 : 0 < rx) (y0 : 0 < ry)
    (nodes : ∀ k l : ℤ, (k = i ∨ k = i + 1) → (l = j ∨ l = j + 1) → h_corner node k l = some (u k l, v k l))
    (i0 : 0 ≤ i) (i1 : i + 1 < node.width) (j0 : 0 ≤ j) (j1 : j + 1 < node.height)
    (west : (i : ℝ) * rx ≤ T.1 - ρ) (east : T.1 + ρ < (i + 1) * rx)
    (south : (j : ℝ) * ry ≤ T.2 - ρ) (north : T.2 + ρ < (j + 1) * ry)
    (ux : |u (i + 1) j - u i j| ≤ px ∧ |u (i + 1) (j + 1) - u i (j + 1)| ≤ px)
    (vx : |v (i + 1) j - v i j| ≤ qx ∧ |v (i + 1) (j + 1) - v i (j + 1)| ≤ qx)
    (uy : |u i (j + 1) - u i j| ≤ py ∧ |u (i + 1) (j + 1) - u (i + 1) j| ≤ py)
    (vy : |v i (j + 1) - v i j| ≤ qy ∧ |v (i + 1) (j + 1) - v (i + 1) j| ≤ qy)
    (ρ0 : 0 ≤ ρ) (L0 : 0 ≤ L) (Lx : px + qx ≤ L * rx) (Ly : py + qy ≤ L * ry)
    (fit : |(GridInv.shift u v i j rx ry T).1| + |(GridInv.shift u v i j rx ry T).2| + L * ρ ≤ ρ)
    (small : L ^ 9 * (|(GridInv.shift u v i j rx ry T).1| + |(GridInv.shift u v i j rx ry T).2|) ≤ 1e-12) :
    ∃ g : ℝ × ℝ, self.apply sets c .Inverse = .ok (⟨angle.adjlon (g.1 + node.extent.west),
        g.2 + node.extent.south, c'.z, c'.t⟩ : engine.Coord ℝ) ∧ len g T ≤ ρ ∧
      len (g.1 + (GridInv.shift u v i j rx ry g).1, g.2 + (GridInv.shift u v i j rx ry g).2) T ≤ 2e-12 * L := by
  subst hnode hrx hry
  set s := GridInv.shift u v i j (Rs.idx set.nodes id).extent.res_x (Rs.idx set.nodes id).extent.res_y with hs
  set D : Set (ℝ × ℝ) := {g | len g T ≤ ρ} with hD
  have box : ∀ g ∈ D, ((i : ℝ) * (Rs.idx set.nodes id).extent.res_x ≤ g.1 ∧
      g.1 < (i + 1) * (Rs.idx set.nodes id).extent.res_x) ∧ ((j : ℝ) * (Rs.idx set.nodes id).extent.res_y ≤ g.2 ∧
      g.2 < (j + 1) * (Rs.idx set.nodes id).extent.res_y) := by
    intro g hg
    have h : |g.1 - T.1| + |g.2 - T.2| ≤ ρ := hg
    have a := abs_le.mp (show |g.1 - T.1| ≤ ρ by linarith [abs_nonneg (g.2 - T.2)])
    have b := abs_le.mp (show |g.2 - T.2| ≤ ρ by linarith [abs_nonneg (g.1 - T.1)])
    exact ⟨⟨by linarith [a.1], by linarith [a.2]⟩, ⟨by linarith [b.1], by linarith [b.2]⟩⟩
  have frac : ∀ (k : ℤ) (r x : ℝ), 0 < r → (k : ℝ) * r ≤ x → x < (k + 1) * r → 0 ≤ x / r - k ∧ x / r - k ≤ 1 := by
    intro k r x r0 lo hi
    have a := (le_div_iff₀ r0).mpr lo
    have b := (div_lt_iff₀ r0).mpr hi
    constructor <;> linarith
  have lip : ∀ g ∈ D, ∀ g' ∈ D, len (s g) (s g') ≤ L * len g g' := by
    intro g hg g' hg'
    have f1 := frac j _ g.2 y0 (box g hg).2.1 (box g hg).2.2
    have f2 := frac i _ g'.1 x0 (box g' hg').1.1 (box g' hg').1.2
    have a := bil_lip (g.1 / (Rs.idx set.nodes id).extent.res_x - i) _ _
      (g'.2 / (Rs.idx set.nodes id).extent.res_y - j) _ _ _ _ px py f1.1 f1.2 f2.1 f2.2 ux.1 ux.2 uy.1 uy.2
    have b := bil_lip (g.1 / (Rs.idx set.nodes id).extent.res_x - i) _ _
      (g'.2 / (Rs.idx set.nodes id).extent.res_y - j) _ _ _ _ qx qy f1.1 f1.2 f2.1 f2.2 vx.1 vx.2 vy.1 vy.2
    have d : ∀ (x x' r : ℝ) (k : ℤ), 0 < r → |x / r - k - (x' / r - k)| = |x - x'| / r := by
      intro x x' r k r0
      rw [show x / r - k - (x' / r - k) = (x - x') / r by ring, abs_div, abs_of_pos r0]
    rw [d _ _ _ _ x0, d _ _ _ _ y0] at a b
    refine le_trans (add_le_add a b) ?_
    have e : ∀ (p q r w : ℝ), 0 < r → p + q ≤ L * r → 0 ≤ w → p * (w / r) + q * (w / r) ≤ L * w := by
      intro p q r w r0 h w0
      have : (p + q) * (w / r) ≤ (L * r) * (w / r) := mul_le_mul_of_nonneg_right h (div_nonneg w0 r0.le)
      rw [show (L * r) * (w / r) = L * w by field_simp] at this
      linarith
    have ex := e px qx _ _ x0 Lx (abs_nonneg (g.1 - g'.1))
    have ey := e py qy _ _ y0 Ly (abs_nonneg (g.2 - g'.2))
    simp only [len]
    rw [mul_add]
    linarith
  have TD : T ∈ D := by simp [hD, len, ρ0]
  have closed : ∀ g ∈ D, (T.1 - (s g).1, T.2 - (s g).2) ∈ D := by
    intro g hg
    have h1 := lip g hg T TD
    have h2 : len g T ≤ ρ := hg
    have h3 := mul_le_mul_of_nonneg_left h2 L0
    have t : ∀ x y : ℝ, |x| ≤ |y| + |x - y| := by
      intro x y
      have := abs_add_le y (x - y)
      rwa [add_sub_cancel] at this
    have e : len (T.1 - (s g).1, T.2 - (s g).2) T = |(s g).1| + |(s g).2| := by
      simp only [len, sub_sub_cancel_left, abs_neg]
    show len (T.1 - (s g).1, T.2 - (s g).2) T ≤ ρ
    rw [e]
    unfold len at h1
    unfold len at h3
    linarith [t (s g).1 (s T).1, t (s g).2 (s T).2]
  have start : (T.1 - (s T).1, T.2 - (s T).2) ∈ D := closed T TD
  obtain ⟨g, gD, run, err⟩ := inverse_converges self sets c c' set id T (s T) s D L L0 hn he hc hf hz
    (fun g hg => in_cell _ u v i j g hw hh x0 y0 nodes i0 i1 j0 j1 (box g hg).1.1 (box g hg).1.2 (box g hg).2.1
      (box g hg).2.2) TD rfl closed start lip small
  exact ⟨g, run, gD, err⟩

/-- There and back on a contracting grid: when the point entered is the image `p + s p` of a point `p` of the region,
the inverse answers within `2e-12 * L / (1 - L)` rad of `p` (sum of both components, in grid offsets). -/
theorem GridInv.round_trip_contracting (self : Horizontal ℝ) (sets : Array (GridSet ℝ)) (c c' : engine.Coord ℝ)
    (set : GridSet ℝ) (id : ℤ) (p T : ℝ × ℝ) (s : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (L : ℝ) (L0 : 0 ≤ L) (L1 : L < 1)
    (hn : sets.all (fun s => s.null) = false) (he : sets.isEmpty = false)
    (hc : enter self.prepare .Inverse c = .ok c') (hf : find_horizontal sets c'.x c'.y = some (.At set id))
    (hz : h_normalize (Rs.idx set.nodes id).extent c'.x c'.y = T)
    (hs : ∀ g ∈ D, h_interpolate (Rs.idx set.nodes id) g.1 g.2 = some (s g))
    (hp : p ∈ D) (image : T = (p.1 + (s p).1, p.2 + (s p).2))
    (hT : T ∈ D) (hD : ∀ g ∈ D, (T.1 - (s g).1, T.2 - (s g).2) ∈ D)
    (h0 : (T.1 - (s T).1, T.2 - (s T).2) ∈ D)
    (hL : ∀ g ∈ D, ∀ g' ∈ D, len (s g) (s g') ≤ L * len g g')
    (small : L ^ 9 * (|(s T).1| + |(s T).2|) ≤ 1e-12) :
    ∃ g : ℝ × ℝ, self.apply sets c .Inverse = .ok (⟨angle.adjlon (g.1 + (Rs.idx set.nodes id).extent.west),
        g.2 + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : engine.Coord ℝ) ∧
      len g p ≤ 2e-12 * L / (1 - L) := by
  obtain ⟨g, gD, run, err⟩ := inverse_converges self sets c c' set id T (s T) s D L L0 hn he hc hf hz hs hT rfl hD
    h0 hL small
  refine ⟨g, run, ?_⟩
  have h := hL p hp g gD
  have tri : len g p ≤ len (g.1 + (s g).1, g.2 + (s g).2) T + len (s p) (s g) := by
    have e : ∀ a b a' b' : ℝ, |a - b| ≤ |a + a' - (b + b')| + |b' - a'| := by
      intro a b a' b'
      have := abs_add_le (a + a' - (b + b')) (b' - a')
      rwa [show a + a' - (b + b') + (b' - a') = a - b by ring] at this
    subst image
    unfold len
    dsimp only
    linarith [e g.1 p.1 (s g).1 (s p).1, e g.2 p.2 (s g).2 (s p).2]
  have sym : len p g = len g p := by
    unfold len
    rw [abs_sub_comm p.1, abs_sub_comm p.2]
  rw [sym] at h
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end ProjModel.Gen.projections.gridshift
