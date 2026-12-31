import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.select.s01

/-! # `iso19111::select`: the order of the candidate operations -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.select

open LotC

/-- `a` goes first by the criterion `f`, the smaller value first, or the two are equal there and `r` says so. -/
def By {β γ : Type} [LinearOrder γ] (f : β → γ) (r : β → β → Prop) (a b : β) : Prop := f a < f b ∨ f a = f b ∧ r a b

/-- A strict weak order: never both ways, and "not before" is transitive. -/
structure Ranks {β : Type} (r : β → β → Prop) : Prop where
  asymm : ∀ a b, r a b → ¬ r b a
  neg : ∀ a b c, ¬ r a b → ¬ r b c → ¬ r a c

/-- One more criterion in front of a strict weak order leaves one. -/
theorem By.ranks {β γ : Type} [LinearOrder γ] (f : β → γ) {r : β → β → Prop} (h : Ranks r) : Ranks (By f r) := by
  constructor
  · rintro a b (h1 | ⟨h1, h2⟩) (k1 | ⟨k1, k2⟩)
    · exact lt_asymm h1 k1
    · exact absurd k1 h1.ne'
    · exact absurd h1 k1.ne'
    · exact h.asymm _ _ h2 k2
  · intro a b c h1 h2 h3
    unfold By at h1 h2
    rw [not_or, not_and] at h1 h2
    have ab : f b ≤ f a := not_lt.1 h1.1
    have bc : f c ≤ f b := not_lt.1 h2.1
    rcases h3 with h3 | ⟨h3, h4⟩
    · exact absurd h3 (not_lt.2 (bc.trans ab))
    · have e1 : f a = f b := le_antisymm (h3 ▸ bc) ab
      have e2 : f b = f c := e1 ▸ h3
      exact h.neg a b c (h1.2 e1) (h2.2 e2) h4

/-- The criteria of the order, the first one first; `false` is smaller than `true`. -/
noncomputable def Before : Characteristics ℝ → Characteristics ℝ → Prop :=
  By (fun c => !c.exportable) <| By (fun c => c.approx) <| By (fun c => c.ballpark_vertical) <| By (fun c => c.null) <|
  By (fun c => !c.grids_available) <| By (fun c => !c.grids_known) <|
  By (fun c => decide (c.accuracy < 0)) <| By (fun c => decide (c.accuracy < 0) && !c.has_grids) <|
  By (fun c => -max c.area 0) <| By (fun c => max c.accuracy 0) <| By (fun c => decide (0 ≤ c.accuracy) && c.has_grids) <|
  By (fun c => !c.xyz_gridshift) <| By (fun c => crosses_etrs89_ensemble c) <|
  By (fun c => c.step_count) <| By (fun c => c.proj_step_count) <|
  By (fun c => is_unlike_ballpark (α := ℝ) c.name) <| By (fun c => Rs.slen c.name) <| By (fun c => is_second_ntf_choice (α := ℝ) c.name) <|
  fun a b => a.name > b.name

theorem before_ranks : Ranks Before := by
  unfold Before
  iterate 18 apply By.ranks
  exact ⟨fun _ _ h k => lt_asymm h k, fun _ _ _ h k => not_lt.2 (le_trans (not_lt.1 h) (not_lt.1 k))⟩

theorem by_first {β : Type} {r : β → β → Prop} {f : β → Bool} {a b : β} {s : Bool} (h : s = true ↔ r a b) :
    (if f a ≠ f b then f a else s) = true ↔ By (fun c => !f c) r a b := by
  unfold By; try dsimp only
  generalize f a = x; generalize f b = y; cases x <;> cases y <;> simp [h]

theorem by_last {β : Type} {r : β → β → Prop} {f : β → Bool} {a b : β} {s : Bool} (h : s = true ↔ r a b) :
    (if f a ≠ f b then !f a else s) = true ↔ By f r a b := by
  unfold By; try dsimp only
  generalize f a = x; generalize f b = y; cases x <;> cases y <;> simp [h]

theorem by_last' {β : Type} {r : β → β → Prop} {f : β → Bool} {a b : β} {s : Bool} (h : s = true ↔ r a b) :
    (if f a ≠ f b then f b else s) = true ↔ By f r a b := by
  unfold By; try dsimp only
  generalize f a = x; generalize f b = y; cases x <;> cases y <;> simp [h]

theorem by_least {β : Type} {r : β → β → Prop} {f : β → Int} {a b : β} {s : Bool} (h : s = true ↔ r a b) :
    (if f a ≠ f b then decide (f a < f b) else s) = true ↔ By f r a b := by
  unfold By
  by_cases e : f a = f b
  · simp [e, h]
  · simp [e]

/-- The larger area goes first, one that is not positive counting for none. -/
theorem by_area (p q : ℝ) (s : Bool) :
    (if 0 < p then (if q < p then true else if p < q then false else s) else if 0 < q then false else s) =
      if max q 0 < max p 0 then true else if max p 0 < max q 0 then false else s := by
  rcases lt_or_ge 0 p with hp | hp <;> rcases lt_or_ge 0 q with hq | hq
  · rw [max_eq_left hp.le, max_eq_left hq.le, if_pos hp]
  · rw [max_eq_left hp.le, max_eq_right hq, if_pos hp, if_pos hp, if_pos (hq.trans_lt hp)]
  · rw [max_eq_right hp, max_eq_left hq.le, if_neg (not_lt.2 hp), if_pos hq, if_neg (not_lt.2 hq.le)]
  · rw [max_eq_right hp, max_eq_right hq, if_neg (not_lt.2 hp), if_neg (not_lt.2 hq), if_neg (lt_irrefl _), if_neg (lt_irrefl _)]

/-- The better accuracy goes first, then the operation without grids: for two known accuracies only. -/
theorem by_accuracy (x y : ℝ) (g k t : Bool) (R : Prop) (h : t = true ↔ R) (same : x < 0 ↔ y < 0) :
    (if 0 ≤ x ∧ x < y then true else if 0 ≤ y ∧ y < x then false else if (0 ≤ x ∧ x = y) ∧ g ≠ k then !g else t) = true ↔
      max x 0 < max y 0 ∨ max x 0 = max y 0 ∧
        ((decide (0 ≤ x) && g) < (decide (0 ≤ y) && k) ∨ (decide (0 ≤ x) && g) = (decide (0 ≤ y) && k) ∧ R) := by
  rcases lt_or_ge x 0 with hx | hx
  · have hy := same.1 hx
    rw [max_eq_right hx.le, max_eq_right hy.le, if_neg (fun c => absurd c.1 (not_le.2 hx)), if_neg (fun c => absurd c.1 (not_le.2 hy)),
      if_neg (fun c => absurd c.1.1 (not_le.2 hx)), decide_eq_false (not_le.2 hx), decide_eq_false (not_le.2 hy), h]
    simp
  · have hy : 0 ≤ y := not_lt.1 fun c => absurd (same.2 c) (not_lt.2 hx)
    rw [max_eq_left hx, max_eq_left hy, decide_eq_true hx, decide_eq_true hy]
    rcases lt_trichotomy x y with c | c | c
    · rw [if_pos ⟨hx, c⟩]; simp [c]
    · subst c
      rw [if_neg (fun c => lt_irrefl _ c.2), if_neg (fun c => lt_irrefl _ c.2)]
      cases g <;> cases k <;> simp [hx, h]
    · rw [if_neg (fun d => lt_asymm c d.2), if_pos ⟨hy, c⟩]
      simp [c.ne', not_lt.2 c.le]

/-- The criteria that are numbers. -/
theorem by_numbers (x y p q : ℝ) (g k t : Bool) (R : Prop) (h : t = true ↔ R) :
    (if decide (0 ≤ x) ≠ decide (0 ≤ y) then decide (0 ≤ x) else
      if (x < 0 ∧ y < 0) ∧ g ≠ k then g else
      if max q 0 < max p 0 then true else if max p 0 < max q 0 then false else
      if 0 ≤ x ∧ x < y then true else if 0 ≤ y ∧ y < x then false else if (0 ≤ x ∧ x = y) ∧ g ≠ k then !g else t) = true ↔
      decide (x < 0) < decide (y < 0) ∨ decide (x < 0) = decide (y < 0) ∧
        ((decide (x < 0) && !g) < (decide (y < 0) && !k) ∨ (decide (x < 0) && !g) = (decide (y < 0) && !k) ∧
          (-max p 0 < -max q 0 ∨ -max p 0 = -max q 0 ∧ (max x 0 < max y 0 ∨ max x 0 = max y 0 ∧
            ((decide (0 ≤ x) && g) < (decide (0 ≤ y) && k) ∨ (decide (0 ≤ x) && g) = (decide (0 ≤ y) && k) ∧ R)))) := by
  have area : ∀ (s : Bool) (T : Prop), (s = true ↔ T) → ((if max q 0 < max p 0 then true else if max p 0 < max q 0 then false else s) = true ↔
      (-max p 0 < -max q 0 ∨ -max p 0 = -max q 0 ∧ T)) := by
    intro s T hs
    generalize max p 0 = P
    generalize max q 0 = Q
    rcases lt_trichotomy P Q with c | c | c
    · rw [if_neg (not_lt.2 c.le), if_pos c]; simp [c.ne, not_lt.2 c.le]
    · subst c; simp [hs]
    · rw [if_pos c]; simp [c]
  rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy
  · have a := area _ _ (by_accuracy x y g k t R h ⟨fun _ => hy, fun _ => hx⟩)
    rw [decide_eq_false (not_le.2 hx), decide_eq_false (not_le.2 hy)] at a ⊢
    rw [decide_eq_true hx, decide_eq_true hy]
    cases g <;> cases k <;> simp only [hx, hy, ne_eq, not_true_eq_false, and_false, and_true, if_false, if_true, true_and, Bool.true_and, Bool.not_false, Bool.not_true, lt_irrefl,
      false_or, reduceCtorEq, not_false_eq_true, Bool.false_lt_true, true_or, false_and, or_false] at a ⊢ <;> first | exact a | decide
  · rw [decide_eq_false (not_le.2 hx), decide_eq_true hy, decide_eq_true hx, decide_eq_false (not_lt.2 hy)]
    simp
  · rw [decide_eq_false (not_le.2 hy), decide_eq_true hx, decide_eq_true hy, decide_eq_false (not_lt.2 hx)]
    simp
  · have a := area _ _ (by_accuracy x y g k t R h ⟨fun c => absurd c (not_lt.2 hx), fun c => absurd c (not_lt.2 hy)⟩)
    rw [decide_eq_true hx, decide_eq_true hy] at a ⊢
    rw [decide_eq_false (not_lt.2 hx), decide_eq_false (not_lt.2 hy), if_neg (fun c => c rfl), if_neg (fun c => absurd c.1.1 (not_lt.2 hx)), a]
    simp

/-- `precedes` is the list of its criteria, in their order. -/
theorem precedes_before (a b : Characteristics ℝ) : precedes a b = true ↔ Before a b := by
  unfold precedes Before
  simp only [id_run, id_pure, num_gt, num_lt, num_ge, num_eq, zero_lit]
  refine by_first (f := fun c : Characteristics ℝ => c.exportable) ?_
  refine by_last (f := fun c : Characteristics ℝ => c.approx) ?_
  refine by_last (f := fun c : Characteristics ℝ => c.ballpark_vertical) ?_
  refine by_last (f := fun c : Characteristics ℝ => c.null) ?_
  refine by_first (f := fun c : Characteristics ℝ => c.grids_available) ?_
  refine by_first (f := fun c : Characteristics ℝ => c.grids_known) ?_
  generalize ht : (if a.xyz_gridshift ≠ b.xyz_gridshift then a.xyz_gridshift else _ : Bool) = t
  have rest : t = true ↔ (By (fun c : Characteristics ℝ => !c.xyz_gridshift) <| By (fun c => crosses_etrs89_ensemble c) <|
      By (fun c => c.step_count) <| By (fun c => c.proj_step_count) <|
      By (fun c => is_unlike_ballpark (α := ℝ) c.name) <| By (fun c => Rs.slen c.name) <| By (fun c => is_second_ntf_choice (α := ℝ) c.name) <|
      fun a b => a.name > b.name) a b := by
    rw [← ht]
    refine by_first (f := fun c : Characteristics ℝ => c.xyz_gridshift) ?_
    refine by_last' (f := fun c : Characteristics ℝ => crosses_etrs89_ensemble c) ?_
    refine by_least (f := fun c : Characteristics ℝ => c.step_count) ?_
    refine by_least (f := fun c : Characteristics ℝ => c.proj_step_count) ?_
    refine by_last' (f := fun c : Characteristics ℝ => is_unlike_ballpark (α := ℝ) c.name) ?_
    refine by_least (f := fun c : Characteristics ℝ => Rs.slen c.name) ?_
    refine by_last' (f := fun c : Characteristics ℝ => is_second_ntf_choice (α := ℝ) c.name) ?_
    exact decide_eq_true_iff
  clear ht
  revert rest
  generalize (By (fun c : Characteristics ℝ => !c.xyz_gridshift) _ : Characteristics ℝ → Characteristics ℝ → Prop) = r
  intro rest
  rw [by_area]
  exact by_numbers _ _ _ _ _ _ _ _ rest

/-- `precedes` is a strict weak order: what a sort needs for its result to be in order. -/
theorem precedes_ranks : Ranks fun a b : Characteristics ℝ => precedes a b = true := by
  constructor
  · intro a b; rw [precedes_before, precedes_before]; exact before_ranks.asymm a b
  · intro a b c; rw [precedes_before, precedes_before, precedes_before]; exact before_ranks.neg a b c

/-- Two operations are never each before the other. -/
theorem precedes_asymm (a b : Characteristics ℝ) (h : precedes a b = true) : precedes b a = false :=
  Bool.eq_false_iff.2 (precedes_ranks.asymm a b h)

/-- No circle: an operation before a second one, which is before a third one, is before the third one. -/
theorem precedes_trans (a b c : Characteristics ℝ) (h1 : precedes a b = true) (h2 : precedes b c = true) : precedes a c = true := by
  by_contra n
  exact precedes_ranks.neg a c b n (precedes_ranks.asymm b c h2) h1

/-- Two operations of which neither goes before the other have the same name, so the same numbers of a name, the same number of steps, the same area when it is positive and the same
accuracy when it is known. -/
theorem precedes_tie (a b : Characteristics ℝ) (h1 : precedes a b = false) (h2 : precedes b a = false) :
    a.name = b.name ∧ a.step_count = b.step_count ∧ a.proj_step_count = b.proj_step_count ∧ max a.area 0 = max b.area 0 ∧
      max a.accuracy 0 = max b.accuracy 0 ∧ (a.exportable, a.approx, a.ballpark_vertical, a.null, a.grids_available, a.grids_known, a.xyz_gridshift) =
        (b.exportable, b.approx, b.ballpark_vertical, b.null, b.grids_available, b.grids_known, b.xyz_gridshift) := by
  have n1 := mt (precedes_before a b).2 (Bool.eq_false_iff.1 h1)
  have n2 := mt (precedes_before b a).2 (Bool.eq_false_iff.1 h2)
  have peel : ∀ {β γ : Type} [LinearOrder γ] (f : β → γ) (r : β → β → Prop) (x y : β), ¬ By f r x y → ¬ By f r y x → f x = f y ∧ ¬ r x y ∧ ¬ r y x := by
    intro β γ _ f r x y m1 m2
    unfold By at m1 m2
    rw [not_or, not_and] at m1 m2
    have e := le_antisymm (not_lt.1 m2.1) (not_lt.1 m1.1)
    exact ⟨e, m1.2 e, m2.2 e.symm⟩
  unfold Before at n1 n2
  obtain ⟨e1, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e2, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e3, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e4, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e5, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e6, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨-, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨-, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e9, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e10, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨-, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e12, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨-, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e14, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨e15, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨-, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨-, n1, n2⟩ := peel _ _ _ _ n1 n2
  obtain ⟨-, n1, n2⟩ := peel _ _ _ _ n1 n2
  refine ⟨le_antisymm (not_lt.1 n1) (not_lt.1 n2), e14, e15, neg_inj.1 e9, e10, ?_⟩
  rw [Bool.not_inj e1, e2, e3, e4, Bool.not_inj e5, Bool.not_inj e6, Bool.not_inj e12]

end ProjModel.Gen.iso19111.select
