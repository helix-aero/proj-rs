import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.deformation.s13

/-! # `deformation`: the vertical grid, the choice of the grid -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.all false

namespace ProjModel.Gen.projections.models.deformation

open LotC ProjModel.Gen.engine

/-- The grid read is one of the list that contains the point, within `1e-5` of a cell. -/
theorem pick_contains (grids : Array (Gen.projections.models.grid.Grid ℝ)) (lam phi : ℝ)
    (g : Gen.projections.models.grid.Grid ℝ) (ok : pick grids lam phi = .ok g) :
    g ∈ grids ∧ g.contains lam phi ((g.res_x + g.res_y) * (REL : ℝ)) = true := by
  unfold pick at ok
  generalize h : grids.find? _ = o at ok
  cases o with
  | none => cases ok
  | some w =>
    cases ok
    exact ⟨Array.mem_of_find?_eq_some h, by have := Array.find?_some h; simpa only [num_add, num_mul] using this⟩

private theorem loop_keeps {β σ : Type} (P : σ → Prop) (f : β → σ → Except TransformError (ForInStep σ))
    (l : List β) (init r : σ) (h0 : P init)
    (step : ∀ x ∈ l, ∀ s s', P s → f x s = .ok s' → ∃ t, s' = .yield t ∧ P t) (h : forIn l init f = .ok r) : P r := by
  induction l generalizing init with
  | nil => cases h; exact h0
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨s', e, h⟩ := bind_eq_ok h
    obtain ⟨t, rfl, ht⟩ := step x (List.mem_cons_self ..) init s' h0 e
    exact ih t ht (fun y hy => step y (List.mem_cons_of_mem _ hy)) h

private theorem index_eq (i j : Int) (h : index (α := ℝ) i = .ok j) : j = i ∧ 0 ≤ i := by
  unfold index at h
  split_ifs at h with hc
  · simp [Except.mapError] at h; exact ⟨h.symm, hc.1⟩
  · simp [Except.mapError] at h

private theorem frac (g : ℝ) (i : Int) (hi : i = trunc_i32 (Num.floor g : ℝ)) (h0 : 0 ≤ i) (h1 : i < 2147483647) :
    0 ≤ g - (i : ℝ) ∧ g - (i : ℝ) ≤ 1 := by
  have e : i = ⌊g⌋ := by
    have : i = Rs.satInt (-2147483648) 2147483647 ((⌊g⌋ : ℤ) : ℝ) := hi
    by_cases a : ⌊g⌋ < -2147483648
    · have : i = -2147483648 := by
        rw [this]; unfold Rs.satInt; simp [a, a.le, Int.floor_intCast] <;> omega
      omega
    by_cases b : 2147483647 < ⌊g⌋
    · have : i = 2147483647 := by
        rw [this]; unfold Rs.satInt; simp [b, b.le, Int.floor_intCast] <;> omega
      omega
    rw [this, satInt_int _ _ _ (by omega) (by omega)]
  rw [e]
  exact ⟨by linarith [Int.floor_le g], by linarith [Int.lt_floor_add_one g]⟩

private theorem mean (g : Gen.projections.models.grid.Grid ℝ) (lo hi gx gy a b c d : ℝ) (i j : Int)
    (hi6 : i = trunc_i32 (Num.floor gx : ℝ)) (hi0 : 0 ≤ i) (hi1 : i < 2147483647)
    (hj6 : j = trunc_i32 (Num.floor gy : ℝ)) (hj0 : 0 ≤ j) (hj1 : j < 2147483647)
    (ha : g.is_missing a = false → lo ≤ a ∧ a ≤ hi) (hb : g.is_missing b = false → lo ≤ b ∧ b ≤ hi)
    (hc : g.is_missing c = false → lo ≤ c ∧ c ≤ hi) (hd : g.is_missing d = false → lo ≤ d ∧ d ≤ hi)
    (s : ℝ × ℝ)
    (hf : forIn (m := Except TransformError)
        #[(a, (1.0 - (gx - dim i)) * (1.0 - (gy - dim j))), (b, (gx - dim i) * (1.0 - (gy - dim j))),
          (c, (1.0 - (gx - dim i)) * (gy - dim j)), (d, (gx - dim i) * (gy - dim j))]
        ((0.0 : ℝ), (0.0 : ℝ)) (fun x t =>
          if ¬ g.is_missing x.1 = true then pure (ForInStep.yield (t.1 + x.1 * x.2, t.2 + x.2))
          else pure (ForInStep.yield (t.1, t.2))) = .ok s)
    (hw : ¬ Num.eq s.2 (0.0 : ℝ)) : lo ≤ s.1 / s.2 ∧ s.1 / s.2 ≤ hi := by
  have fx := frac gx i hi6 hi0 hi1
  have fy := frac gy j hj6 hj0 hj1
  have ei : (dim i : ℝ) = (i : ℝ) := rfl
  have ej : (dim j : ℝ) = (j : ℝ) := rfl
  rw [← Array.forIn_toList] at hf
  have key : lo * s.2 ≤ s.1 ∧ s.1 ≤ hi * s.2 ∧ 0 ≤ s.2 := by
    refine loop_keeps (fun t : ℝ × ℝ => lo * t.2 ≤ t.1 ∧ t.1 ≤ hi * t.2 ∧ 0 ≤ t.2) _ _ _ s
      (by simp [zero_lit]) ?_ hf
    intro x hx t t' ht e
    have hx' : 0 ≤ x.2 ∧ (¬ g.is_missing x.1 = true → lo ≤ x.1 ∧ x.1 ≤ hi) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, ei, ej, one_lit, num_sub, num_mul] at hx
      have x0 := fx.1
      have x1 : 0 ≤ 1 - (gx - (i : ℝ)) := by linarith [fx.2]
      have y0 := fy.1
      have y1 : 0 ≤ 1 - (gy - (j : ℝ)) := by linarith [fy.2]
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact ⟨mul_nonneg ‹_› ‹_›, fun h => by first
          | exact ha (by simpa using h) | exact hb (by simpa using h)
          | exact hc (by simpa using h) | exact hd (by simpa using h)⟩
    by_cases hv : ¬ g.is_missing x.1 = true
    · rw [if_pos hv] at e
      cases e
      obtain ⟨l, u⟩ := hx'.2 hv
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp only [num_add, num_mul]; nlinarith [ht.1, mul_le_mul_of_nonneg_right l hx'.1]
      · simp only [num_add, num_mul]; nlinarith [ht.2.1, mul_le_mul_of_nonneg_right u hx'.1]
      · simp only [num_add]; linarith [ht.2.2, hx'.1]
    · rw [if_neg hv] at e; cases e; exact ⟨_, rfl, ht⟩
  have pos : 0 < s.2 := lt_of_le_of_ne key.2.2 (fun h => hw (by rw [zero_lit]; exact h.symm))
  exact ⟨(le_div_iff₀ pos).mpr key.1, (div_le_iff₀ pos).mpr key.2.1⟩

/-- The vertical velocity read lies between the bounds of the grid's valid nodes: it is a weighted mean of
them, and a no-data value never enters it. The width and height fit in an `i32`, as the file reader gives. -/
theorem sample_vertical_bounded (grids : Array (Gen.projections.models.grid.Grid ℝ)) (lam phi r lo hi : ℝ)
    (hg : ∀ g ∈ grids, g.width ≤ 2147483647 ∧ g.height ≤ 2147483647 ∧
      ∀ i j w, g.value i j 0 = some w → g.is_missing w = false → lo ≤ w ∧ w ≤ hi)
    (ok : sample_vertical grids lam phi = .ok r) : lo ≤ r ∧ r ≤ hi := by
  unfold sample_vertical at ok
  obtain ⟨g, hp, ok⟩ := bind_eq_ok ok
  obtain ⟨hw, hh, hv⟩ := hg g (pick_contains grids lam phi g hp).1
  have val : ∀ i j w, Rs.okOr (g.value i j 0) TransformError.OutsideGrid = .ok w → g.is_missing w = false →
      lo ≤ w ∧ w ≤ hi := by
    intro i j w e
    cases h : g.value i j 0 with
    | none => rw [h] at e; cases e
    | some v => rw [h] at e; cases e; exact hv i j _ h
  dsimp (config := { zeta := true, zetaDelta := true }) only at ok
  by_cases hgeo : g.geographic = true
  swap
  · rw [if_pos hgeo] at ok; cases ok
  rw [if_neg (not_not_intro hgeo)] at ok
  simp only [except_throw, except_bind_error] at ok
  by_cases h1 : lam < g.west
  on_goal 1 => rw [if_pos h1] at ok
  on_goal 2 =>
    rw [if_neg h1] at ok
    by_cases h2 : lam > g.east
    on_goal 1 => rw [if_pos h2] at ok
    on_goal 2 => rw [if_neg h2] at ok
  all_goals
    generalize hneg : (decide (_ < (0 : Int)) || decide (_ < (0 : Int))) = bad at ok
    cases bad
    swap
    · rw [if_neg (by simp)] at ok; cases ok
    rw [if_pos (by simp)] at ok
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hneg
    obtain ⟨w3, e3, ok⟩ := bind_eq_ok ok
    obtain ⟨q3, -⟩ := index_eq _ _ e3
    by_cases hW : w3 ≥ g.width
    · rw [if_neg (not_not_intro (decide_eq_true hW)), if_pos (decide_eq_true hW)] at ok; cases ok
    rw [if_pos (by simpa using hW)] at ok
    simp only [ge_iff_le, not_le] at hW
    obtain ⟨w5, e5, ok⟩ := bind_eq_ok ok
    obtain ⟨q5, -⟩ := index_eq _ _ e5
    by_cases hH : w5 ≥ g.height
    · rw [if_pos (decide_eq_true hH)] at ok; cases ok
    rw [if_neg (by simpa using hH)] at ok
    simp only [ge_iff_le, not_le] at hH
    obtain ⟨i, e6, ok⟩ := bind_eq_ok ok
    obtain ⟨ei, -⟩ := index_eq _ _ e6
    obtain ⟨j, e8, ok⟩ := bind_eq_ok ok
    obtain ⟨ej, -⟩ := index_eq _ _ e8
    obtain ⟨a, ea, ok⟩ := bind_eq_ok ok
    obtain ⟨b, eb, ok⟩ := bind_eq_ok ok
    obtain ⟨c, ec, ok⟩ := bind_eq_ok ok
    obtain ⟨d, ed, ok⟩ := bind_eq_ok ok
    obtain ⟨t, hf, ok⟩ := bind_eq_ok ok
    split at ok
    · cases ok
    rename_i hz
    cases ok
    exact mean g lo hi _ _ a b c d i j ei (by omega) (by omega) ej (by omega) (by omega)
      (val _ _ _ ea) (val _ _ _ eb) (val _ _ _ ec) (val _ _ _ ed) t hf hz

end ProjModel.Gen.projections.models.deformation
