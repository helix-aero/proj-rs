import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift` bilinear inverse on a contracting grid: it answers, position and height agree -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The sum of the absolute values of the two components of the difference. -/
private def len (x y : ℝ × ℝ) : ℝ := |x.1 - y.1| + |x.2 - y.2|

/-- The loop body of the inverse, on a single grid, run from a guess whose miss is small enough for the rounds left. -/
private theorem loop_okG {ε β : Type} (s : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (T : ℝ × ℝ) (L A : ℝ) (L0 : 0 ≤ L)
    (hD : ∀ g ∈ D, (T.1 - (s g).1, T.2 - (s g).2) ∈ D)
    (hL : ∀ g ∈ D, ∀ g' ∈ D, len (s g) (s g') ≤ L * len g g') (small : L ^ 9 * A ≤ 1e-12)
    (S : ℝ × ℝ → Shift ℝ) (hS : ∀ g, s g = ((S g).x, (S g).y)) (mk : ℝ × ℝ → Shift ℝ → ℤ → β) (f : ℕ → β → Except ε (ForInStep β))
    (hf : ∀ a (g : ℝ × ℝ) (sh : Shift ℝ) (m : ℤ), g ∈ D → 0 < m → f a (mk g sh m) =
      if (g.1 + (s g).1 - T.1) * (g.1 + (s g).1 - T.1) + (g.2 + (s g).2 - T.2) * (g.2 + (s g).2 - T.2) ≤ 1e-12 * 1e-12
      then .ok (.done (mk (T.1 - (s g).1, T.2 - (s g).2) (S g) (m - 1)))
      else .ok (.yield (mk (T.1 - (s g).1, T.2 - (s g).2) (S g) (m - 1)))) :
    ∀ (k : ℕ) (l : List ℕ) (g : ℝ × ℝ) (sh : Shift ℝ), k < 9 → k < l.length → g ∈ D →
      len (g.1 + (s g).1, g.2 + (s g).2) T ≤ L ^ (9 - k) * A →
      ∃ g₀ ∈ D, ∃ m : ℤ, 0 < m ∧ |g₀.1 + (s g₀).1 - T.1| ≤ 1e-12 ∧ |g₀.2 + (s g₀).2 - T.2| ≤ 1e-12 ∧
        forIn l (mk g sh ((k : ℤ) + 2)) f = .ok (mk (T.1 - (s g₀).1, T.2 - (s g₀).2) (S g₀) m) := by
  intro k
  induction k with
  | zero =>
    intro l g sh _ hl hg hb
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
    rw [List.forIn_cons, hf a g sh _ hg (by norm_num), if_pos sq]
    rfl
  | succ k ih =>
    intro l g sh hk hl hg hb
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
    have hm : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) + 2 := by positivity
    rw [List.forIn_cons, hf a g sh _ hg hm]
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
      obtain ⟨g₀, h₀, m, mp, r1, r2, run⟩ := ih l' _ (S g) (by omega) (by simp at hl; omega) hg' hb'
      refine ⟨g₀, h₀, m, mp, r1, r2, ?_⟩
      simp only [eq, bind, Except.bind]
      exact run

/-- `gridshift` inverse, bilinear, one grid. `S` is the shift the grid gives on a region `D` that the iteration does not
leave, its horizontal part `L`-Lipschitz there. If `L ^ 9` times the horizontal shift at the point is at most `1e-12`,
the inverse answers with a point `g` of the region that goes forward to the point within `2e-12 * L`, and the height it
takes off is the one read at a point `g0` within `2e-12` of `g`. -/
theorem GridInv.generic_inverse_converges (self : Generic ℝ) (sets : Array (GridSet ℝ)) (kind : String)
    (c : engine.Coord ℝ) (set : GridSet ℝ) (id : ℤ) (plan : Plan) (T : ℝ × ℝ) (S : ℝ × ℝ → Shift ℝ)
    (D : Set (ℝ × ℝ)) (L : ℝ) (L0 : 0 ≤ L)
    (hp : plan_for set id kind self.model.interpolation self.model.height = some plan) (bil : plan.bilinear = true)
    (hz : normalize_xy (Rs.idx set.nodes id).extent c.x c.y = (T.1, T.2))
    (hs : ∀ g ∈ D, g_interpolate set id (g.1, g.2) plan = some (S g))
    (hT : T ∈ D) (hD : ∀ g ∈ D, (T.1 - (S g).x, T.2 - (S g).y) ∈ D)
    (h0 : (T.1 - (S T).x, T.2 - (S T).y) ∈ D)
    (hL : ∀ g ∈ D, ∀ g' ∈ D, |(S g).x - (S g').x| + |(S g).y - (S g').y| ≤ L * (|g.1 - g'.1| + |g.2 - g'.2|))
    (small : L ^ 9 * (|(S T).x| + |(S T).y|) ≤ 1e-12) :
    ∃ g g0 : ℝ × ℝ, g ∈ D ∧ g0 ∈ D ∧ self.one sets kind .Full c .Inverse (.At set id) =
        .ok (⟨if (Rs.idx set.nodes id).extent.geographic = true then angle.adjlon g.1 else g.1, g.2,
          c.z - (S g0).z, c.t⟩ : engine.Coord ℝ) ∧
      |g.1 + (S g).x - T.1| + |g.2 + (S g).y - T.2| ≤ 2e-12 * L ∧ |g.1 - g0.1| + |g.2 - g0.2| ≤ 2e-12 := by
  unfold Generic.one
  dsimp only
  rw [hp]
  simp only [Rs.okOr, except_bind_ok, hz, hs T hT, num_isFinite, not_true, or_self, if_false, Bool.false_eq_true, bil,
    if_true, num_sub]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ × ℝ → ℝ × ℝ, s = fun g => ((S g).x, (S g).y) := ⟨_, rfl⟩
  have sS : ∀ g, s g = ((S g).x, (S g).y) := by intro g; rw [hsdef]
  have hD' : ∀ g ∈ D, (T.1 - (s g).1, T.2 - (s g).2) ∈ D := by intro g hg; rw [sS]; exact hD g hg
  have hL' : ∀ g ∈ D, ∀ g' ∈ D, len (s g) (s g') ≤ L * len g g' := by
    intro g hg g' hg'; rw [sS, sS]; exact hL g hg g' hg'
  have h0' : (T.1 - (S T).x, T.2 - (S T).y) ∈ D := h0
  have first : len ((T.1 - (S T).x) + (s (T.1 - (S T).x, T.2 - (S T).y)).1,
        (T.2 - (S T).y) + (s (T.1 - (S T).x, T.2 - (S T).y)).2) T ≤ L ^ (9 - 8) * (|(S T).x| + |(S T).y|) := by
    have e2 : len ((T.1 - (S T).x) + (s (T.1 - (S T).x, T.2 - (S T).y)).1,
        (T.2 - (S T).y) + (s (T.1 - (S T).x, T.2 - (S T).y)).2) T
        = len (s (T.1 - (S T).x, T.2 - (S T).y)) (s T) := by
      simp only [len, sS T]
      congr 2 <;> ring
    have e3 : len (T.1 - (S T).x, T.2 - (S T).y) T = |(S T).x| + |(S T).y| := by
      simp only [len]
      rw [← abs_neg (S T).x, ← abs_neg (S T).y]
      congr 2 <;> ring
    rw [e2]
    simpa [e3] using hL' _ h0' T hT
  have finish : ∀ g₀ ∈ D, |g₀.1 + (s g₀).1 - T.1| ≤ 1e-12 → |g₀.2 + (s g₀).2 - T.2| ≤ 1e-12 →
      |(T.1 - (S g₀).x) + (S (T.1 - (S g₀).x, T.2 - (S g₀).y)).x - T.1|
          + |(T.2 - (S g₀).y) + (S (T.1 - (S g₀).x, T.2 - (S g₀).y)).y - T.2| ≤ 2e-12 * L ∧
        |(T.1 - (S g₀).x) - g₀.1| + |(T.2 - (S g₀).y) - g₀.2| ≤ 2e-12 := by
    intro g₀ g0D r1 r2
    rw [sS] at r1 r2
    have near : |(T.1 - (S g₀).x) - g₀.1| + |(T.2 - (S g₀).y) - g₀.2| ≤ 2e-12 := by
      rw [abs_sub_comm] at r1 r2
      have e1 : (T.1 - (S g₀).x) - g₀.1 = T.1 - (g₀.1 + (S g₀).x) := by ring
      have e2 : (T.2 - (S g₀).y) - g₀.2 = T.2 - (g₀.2 + (S g₀).y) := by ring
      rw [e1, e2]
      dsimp only at r1 r2
      linarith
    refine ⟨?_, near⟩
    have h := hL _ (hD g₀ g0D) g₀ g0D
    have m := mul_le_mul_of_nonneg_left near L0
    have e1 : ∀ a b : ℝ, T.1 - a + b - T.1 = b - a := by intros; ring
    have e2 : ∀ a b : ℝ, T.2 - a + b - T.2 = b - a := by intros; ring
    rw [e1, e2]
    linarith
  have key : ∀ (f : ℕ → GridSet ℝ × ℤ × Plan × Extent ℝ × ℝ × ℝ × Shift ℝ × ℝ × ℝ × ℤ →
        Except engine.TransformError (ForInStep (GridSet ℝ × ℤ × Plan × Extent ℝ × ℝ × ℝ × Shift ℝ × ℝ × ℝ × ℤ)))
      (K : GridSet ℝ × ℤ × Plan × Extent ℝ × ℝ × ℝ × Shift ℝ × ℝ × ℝ × ℤ →
        Except engine.TransformError (engine.Coord ℝ)),
      (∀ i (g : ℝ × ℝ) (sh : Shift ℝ) (m : ℤ), g ∈ D → 0 < m →
        f i (set, id, plan, (Rs.idx set.nodes id).extent, T.1, T.2, sh, g.1, g.2, m) =
        if (g.1 + (s g).1 - T.1) * (g.1 + (s g).1 - T.1) + (g.2 + (s g).2 - T.2) * (g.2 + (s g).2 - T.2)
            ≤ 1e-12 * 1e-12
        then .ok (.done (set, id, plan, (Rs.idx set.nodes id).extent, T.1, T.2, S g, T.1 - (s g).1, T.2 - (s g).2,
          m - 1))
        else .ok (.yield (set, id, plan, (Rs.idx set.nodes id).extent, T.1, T.2, S g, T.1 - (s g).1, T.2 - (s g).2,
          m - 1))) →
      (∀ (g : ℝ × ℝ) (sh : Shift ℝ) (m : ℤ), 0 < m →
        K (set, id, plan, (Rs.idx set.nodes id).extent, T.1, T.2, sh, g.1, g.2, m) =
        .ok (⟨if (Rs.idx set.nodes id).extent.geographic = true then angle.adjlon g.1 else g.1, g.2,
          c.z - sh.z, c.t⟩ : engine.Coord ℝ)) →
      ∃ g g0 : ℝ × ℝ, g ∈ D ∧ g0 ∈ D ∧
        (forIn (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step)
            (set, id, plan, (Rs.idx set.nodes id).extent, T.1, T.2, S T, T.1 - (S T).x, T.2 - (S T).y,
              (MAX_ITER (α := ℝ))) f >>= K) =
          .ok (⟨if (Rs.idx set.nodes id).extent.geographic = true then angle.adjlon g.1 else g.1, g.2,
            c.z - (S g0).z, c.t⟩ : engine.Coord ℝ) ∧
        |g.1 + (S g).x - T.1| + |g.2 + (S g).y - T.2| ≤ 2e-12 * L ∧ |g.1 - g0.1| + |g.2 - g0.2| ≤ 2e-12 := by
    intro f K hf' hK
    obtain ⟨g₀, g0D, m, mp, r1, r2, hrun⟩ := loop_okG (ε := engine.TransformError) s D T L
      (|(S T).x| + |(S T).y|) L0 hD' hL' small S sS
      (fun g sh m => (set, id, plan, (Rs.idx set.nodes id).extent, T.1, T.2, sh, g.1, g.2, m)) f hf' 8
      (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) (T.1 - (S T).x, T.2 - (S T).y)
      (S T) (by norm_num) (by simp [Std.Legacy.Range.size, Rs.loopFuel]) h0' first
    have ten : (MAX_ITER (α := ℝ)) = ((8 : ℕ) : ℤ) + 2 := by simp [MAX_ITER]
    have hg := hD' g₀ g0D
    rw [sS] at hg
    obtain ⟨res, near⟩ := finish g₀ g0D r1 r2
    refine ⟨(T.1 - (S g₀).x, T.2 - (S g₀).y), g₀, hg, g0D, ?_, res, near⟩
    rw [ten, hrun]
    simp only [sS]
    exact hK (T.1 - (S g₀).x, T.2 - (S g₀).y) (S g₀) m mp
  refine key _ _ ?_ ?_
  · intro i g sh m hg hm
    dsimp only
    rw [if_neg (not_not.mpr hm), hs g hg]
    dsimp only
    simp only [num_isFinite, not_true, if_false, TOL2, num_le, num_mul, num_add, num_sub, sS]
    have t : (1.0e-12 : ℝ) = 1e-12 := by norm_num
    have u : ∀ x y z : ℝ, x - (x + y - z) = z - y := by intros; ring
    simp only [t, u]
    rfl
  · intro g sh m hm
    dsimp only
    rw [if_neg (by omega)]
    rfl

end ProjModel.Gen.projections.gridshift
