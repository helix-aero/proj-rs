import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s00

/-! # The factor in time of a deformation model, given by rows: a line without a jump, through every row -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X4Factor

open Gen.projections.models.defmodel LotC

/-- The date of a row, and its factor. -/
noncomputable def x4_t (model : Array (EpochScaleFactor ℝ)) (i : ℤ) : ℝ := (Rs.idx model i).epoch.decimal_year

noncomputable def x4_f (model : Array (EpochScaleFactor ℝ)) (i : ℤ) : ℝ := (Rs.idx model i).scale_factor

/-- The straight line through the rows `i` and `i + 1`. -/
noncomputable def x4_seg (model : Array (EpochScaleFactor ℝ)) (i : ℤ) (t : ℝ) : ℝ :=
  (x4_f model i * (x4_t model (i + 1) - t) + x4_f model (i + 1) * (t - x4_t model i)) / (x4_t model (i + 1) - x4_t model i)

/-- What a model holds: at least a row, dates that go up, and at an end where the factor outside is `zero` a row that is zero. -/
structure X4Rows (before after : Bound) (model : Array (EpochScaleFactor ℝ)) : Prop where
  some : 0 < model.size
  up : ∀ i : ℤ, 0 ≤ i → i + 1 < model.size → x4_t model i < x4_t model (i + 1)
  first : before = .Zero → x4_f model 0 = 0
  last : after = .Zero → x4_f model ((model.size : ℤ) - 1) = 0

theorem x4_up (model : Array (EpochScaleFactor ℝ)) (up : ∀ i : ℤ, 0 ≤ i → i + 1 < model.size → x4_t model i < x4_t model (i + 1)) (i : ℤ) (n : ℕ) (h0 : 0 ≤ i) (h : i + n < model.size) :
    x4_t model i ≤ x4_t model (i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := up (i + n) (by omega) (by push_cast at h; omega)
    push_cast at h ⊢
    rw [← add_assoc]
    linarith [ih (by omega)]

theorem x4_le (model : Array (EpochScaleFactor ℝ)) (up : ∀ i : ℤ, 0 ≤ i → i + 1 < model.size → x4_t model i < x4_t model (i + 1)) (i j : ℤ) (h0 : 0 ≤ i) (hj : i ≤ j) (h : j < model.size) :
    x4_t model i ≤ x4_t model j := by
  obtain ⟨n, rfl⟩ := Int.le.dest hj
  exact x4_up model up i n h0 h

/-- What the factor is before the first row, and from the last row on. -/
noncomputable def x4_before (before : Bound) (model : Array (EpochScaleFactor ℝ)) (t : ℝ) : ℝ :=
  match before with
  | .Zero => 0
  | .Constant => x4_f model 0
  | .Linear => if (model.size : ℤ) = 1 then x4_f model 0 else x4_seg model 0 t

noncomputable def x4_after (after : Bound) (model : Array (EpochScaleFactor ℝ)) (t : ℝ) : ℝ :=
  match after with
  | .Zero => 0
  | .Constant => x4_f model ((model.size : ℤ) - 1)
  | .Linear => if (model.size : ℤ) = 1 then x4_f model 0 else x4_seg model ((model.size : ℤ) - 2) t

/-- The three cases of the code, in one: before the first row, between two rows, from the last row on. -/
theorem x4_cases (before after : Bound) (model : Array (EpochScaleFactor ℝ)) (R : X4Rows before after model) (t : ℝ) :
    (t < x4_t model 0 → piecewise before after model t = x4_before before model t) ∧
    (∀ i : ℤ, 0 ≤ i → i + 1 < model.size → x4_t model i ≤ t → t < x4_t model (i + 1) → piecewise before after model t = x4_seg model i t) ∧
    (x4_t model ((model.size : ℤ) - 1) ≤ t → piecewise before after model t = x4_after after model t) := by
  obtain ⟨some, up, -, -⟩ := R
  have ne : ¬ model.isEmpty = true := by simp; rintro rfl; simp at some
  refine ⟨fun h => ?_, fun i h0 h1 t0 t1 => ?_, fun h => ?_⟩
  · have h : t < (Rs.idx model 0).epoch.decimal_year := h
    unfold piecewise
    simp only [ne, h, if_true, if_false, id_run, id_pure, num_lt, num_mul, num_sub, num_div, num_add, num_eq, zero_lit, Bool.false_eq_true]
    cases before
    · rfl
    · rfl
    · by_cases c : (model.size : ℤ) = 1
      · simp only [Int.ofNat_eq_natCast, c, if_true, x4_before]; rfl
      · have := up 0 (le_refl _) (by omega)
        simp only [Int.ofNat_eq_natCast, c, if_false]
        have this : (Rs.idx model 0).epoch.decimal_year ≠ (Rs.idx model 1).epoch.decimal_year := ne_of_lt this
        rw [if_neg this, x4_before, if_neg c]; rfl
  · have first : ¬ t < (Rs.idx model 0).epoch.decimal_year := not_lt.mpr (le_trans (x4_le model up 0 i (le_refl _) h0 (by omega)) t0)
    unfold piecewise
    simp only [ne, first, if_false, id_bind, num_lt, num_mul, num_sub, num_div, num_add, num_eq, zero_lit, Bool.false_eq_true]
    generalize hv : x4_seg model i t = v
    generalize hs : Id.run (forIn (Rs.rangeI 1 (Int.ofNat model.size)) _ _) = s
    have key : s = (Option.some v, ()) := by
      rw [← hs]
      refine range_inv 1 _ (by simp only [Int.ofNat_eq_natCast]; omega) _ _ (fun k s => s = (none, ()) ∧ k ≤ i + 1) (fun s => s = (Option.some v, ()))
        ⟨rfl, by omega⟩ ?_ ?_
      · rintro s ⟨-, h⟩; simp only [Int.ofNat_eq_natCast] at h; omega
      · rintro k s k0 k1 ⟨rfl, h⟩
        simp only [Int.ofNat_eq_natCast] at k1
        by_cases c : k = i + 1
        · subst c
          left
          refine ⟨_, by rw [if_pos (show t < (Rs.idx model (i + 1)).epoch.decimal_year from t1)]; rfl, ?_⟩
          rw [← hv, add_sub_cancel_right]; rfl
        · right
          have : (Rs.idx model k).epoch.decimal_year ≤ t := le_trans (x4_le model up k i (by omega) (by omega) (by omega)) t0
          refine ⟨_, by rw [if_neg (not_lt.mpr this)]; rfl, rfl, by omega⟩
    rw [key]; rfl
  · have below : ∀ j : ℤ, 0 ≤ j → j < model.size → (Rs.idx model j).epoch.decimal_year ≤ t := fun j h0 h1 =>
      le_trans (x4_le model up j ((model.size : ℤ) - 1) h0 (by omega) (by omega)) h
    have first : ¬ t < (Rs.idx model 0).epoch.decimal_year := not_lt.mpr (below 0 (le_refl _) (by omega))
    unfold piecewise
    simp only [ne, first, if_false, id_bind, num_lt, num_mul, num_sub, num_div, num_add, num_eq, zero_lit, Bool.false_eq_true]
    generalize hs : Id.run (forIn (Rs.rangeI 1 (Int.ofNat model.size)) _ _) = s
    have key : s = (none, ()) := by
      rw [← hs]
      refine range_inv 1 _ (by simp only [Int.ofNat_eq_natCast]; omega) _ _ (fun k s => s = (none, ())) (fun s => s = (none, ())) rfl (fun _ h => h) ?_
      rintro k s k0 k1 rfl
      simp only [Int.ofNat_eq_natCast] at k1
      exact Or.inr ⟨_, by rw [if_neg (not_lt.mpr (below k (by omega) k1))]; rfl, rfl⟩
    rw [key]
    cases after
    · rfl
    · rfl
    · by_cases c : (model.size : ℤ) = 1
      · simp only [Int.ofNat_eq_natCast, c, if_true, id_run, id_pure, sub_self, x4_after]; rfl
      · have := up ((model.size : ℤ) - 2) (by omega) (by omega)
        rw [show (model.size : ℤ) - 2 + 1 = (model.size : ℤ) - 1 by ring] at this
        simp only [Int.ofNat_eq_natCast, c, if_false, id_run, id_pure]
        have this : (Rs.idx model ((model.size : ℤ) - 2)).epoch.decimal_year ≠ (Rs.idx model ((model.size : ℤ) - 1)).epoch.decimal_year := ne_of_lt this
        rw [if_neg this, x4_after, if_neg c, x4_seg, show (model.size : ℤ) - 2 + 1 = (model.size : ℤ) - 1 by ring]; rfl

theorem x4_seg_left (model : Array (EpochScaleFactor ℝ)) (i : ℤ) (h : x4_t model i < x4_t model (i + 1)) : x4_seg model i (x4_t model i) = x4_f model i := by
  have : x4_t model (i + 1) - x4_t model i ≠ 0 := by linarith
  unfold x4_seg; field_simp; ring

theorem x4_seg_right (model : Array (EpochScaleFactor ℝ)) (i : ℤ) (h : x4_t model i < x4_t model (i + 1)) : x4_seg model i (x4_t model (i + 1)) = x4_f model (i + 1) := by
  have : x4_t model (i + 1) - x4_t model i ≠ 0 := by linarith
  unfold x4_seg; field_simp; ring

theorem x4_seg_cont (model : Array (EpochScaleFactor ℝ)) (i : ℤ) : Continuous (x4_seg model i) := by unfold x4_seg; fun_prop

/-- At the date of every row, the first and the last included, the factor is the one of the row. -/
theorem x4_at_row (before after : Bound) (model : Array (EpochScaleFactor ℝ)) (R : X4Rows before after model) (i : ℤ) (h0 : 0 ≤ i) (h1 : i < model.size) :
    TimeFunction.evaluate_at (.Piecewise before after model) (x4_t model i) = x4_f model i := by
  show piecewise before after model (x4_t model i) = _
  obtain ⟨-, a, b⟩ := x4_cases before after model R (x4_t model i)
  by_cases c : i + 1 < model.size
  · rw [a i h0 c (le_refl _) (R.up i h0 c), x4_seg_left model i (R.up i h0 c)]
  · have e : i = (model.size : ℤ) - 1 := by omega
    rw [b (by rw [e])]
    unfold x4_after
    cases after
    · rw [e]; exact (R.last rfl).symm
    · rw [e]
    · split_ifs with d
      · rw [e, d]; rfl
      · have := x4_seg_right model ((model.size : ℤ) - 2) (R.up _ (by omega) (by omega))
        rw [show (model.size : ℤ) - 2 + 1 = i by omega] at this
        exact this

theorem x4_imp (p : Prop) (S : Set ℝ) (h : IsClosed S) : IsClosed {t | p → t ∈ S} := by
  by_cases c : p
  · simpa [c] using h
  · simp [c]

/-- The factor has no jump at any date: neither from one stretch to the next, nor where the rows begin and end. -/
theorem x4_continuous (before after : Bound) (model : Array (EpochScaleFactor ℝ)) (R : X4Rows before after model) :
    Continuous (TimeFunction.evaluate_at (.Piecewise before after model)) := by
  show Continuous (piecewise before after model)
  have row : ∀ i : ℤ, 0 ≤ i → i < model.size → piecewise before after model (x4_t model i) = x4_f model i := x4_at_row before after model R
  have some := R.some
  let D : Fin (model.size + 1) → Set ℝ := fun k => {t | (k.val ≠ 0 → x4_t model ((k.val : ℤ) - 1) ≤ t) ∧ (k.val ≠ model.size → t ≤ x4_t model k.val)}
  have closed : ∀ k, IsClosed (D k) := fun k => (x4_imp (k.val ≠ 0) _ isClosed_Ici).inter (x4_imp (k.val ≠ model.size) _ isClosed_Iic)
  refine LocallyFinite.continuous (f := D) (locallyFinite_of_finite D) ?_ closed ?_
  · rw [Set.eq_univ_iff_forall]
    intro t
    rw [Set.mem_iUnion]
    by_contra h
    push Not at h
    have all : ∀ k : ℕ, k ≤ model.size → k ≠ 0 → x4_t model ((k : ℤ) - 1) ≤ t := by
      intro k
      induction k with
      | zero => intro _ h; exact absurd rfl h
      | succ k ih =>
        intro hk _
        have := h ⟨k, by omega⟩
        by_contra c
        refine this ⟨fun e => ih (by omega) e, fun _ => ?_⟩
        push_cast at c
        rw [add_sub_cancel_right] at c
        exact (not_le.mp c).le
    exact h ⟨model.size, by omega⟩ ⟨fun e => all _ (le_refl _) e, fun e => absurd rfl e⟩
  · intro k
    obtain ⟨k, hk⟩ := k
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · refine ContinuousOn.congr (f := x4_before before model) ?_ ?_
      · unfold x4_before
        cases before
        · exact continuousOn_const
        · exact continuousOn_const
        · dsimp only; split_ifs
          · exact continuousOn_const
          · exact (x4_seg_cont model 0).continuousOn
      · intro t ht
        have ht : t ≤ x4_t model 0 := ht.2 (by show 0 ≠ _; omega)
        rcases lt_or_eq_of_le ht with c | c
        · exact (x4_cases before after model R t).1 c
        · rw [c, row 0 (le_refl _) (by omega)]; unfold x4_before
          cases before
          · exact R.first rfl
          · rfl
          · dsimp only; split_ifs
            · rfl
            · exact (x4_seg_left model 0 (R.up 0 (le_refl _) (by omega))).symm
    · by_cases c : k = model.size
      · refine ContinuousOn.congr (f := x4_after after model) ?_ ?_
        · unfold x4_after
          cases after
          · exact continuousOn_const
          · exact continuousOn_const
          · dsimp only; split_ifs
            · exact continuousOn_const
            · exact (x4_seg_cont model _).continuousOn
        · intro t ht
          have ht := ht.1 (by show k ≠ 0; omega)
          subst c
          exact (x4_cases before after model R t).2.2 ht
      · refine (x4_seg_cont model ((k : ℤ) - 1)).continuousOn.congr ?_
        intro t ht
        have h1 := ht.1 (by show k ≠ 0; omega)
        have h2 := ht.2 c
        dsimp only at h1 h2
        have up := R.up ((k : ℤ) - 1) (by omega) (by omega)
        rcases lt_or_eq_of_le h2 with d | d
        · exact (x4_cases before after model R t).2.1 ((k : ℤ) - 1) (by omega) (by omega) h1 (by rw [sub_add_cancel]; exact d)
        · have := x4_seg_right model ((k : ℤ) - 1) up
          rw [sub_add_cancel] at this
          rw [d, row k (by omega) (by omega), this]

end ProjModel.X4Factor
