import ProjProofs.Iso.Alternatives
import ProjProofs.Iso.U7Alternatives
import ProjModel.Gen.iso19111.alternatives.s16

/-! # `iso19111::alternatives`: what `transform` answers for a point -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace ProjModel.Gen.iso19111.alternatives

open LotC

/-- `r` is what the pipeline of the candidate `k` answers for the point. -/
def Ran (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (k : ℤ) (r : Gen.engine.Coord ℝ) : Prop :=
  ∃ op, (Rs.idx self.items k).pipeline self.grids = some op ∧ apply op coord way = .ok r

/-- When the candidate `k` is not the current one, the log names it. -/
def Named (self : Alternatives ℝ) (k : ℤ) (log : Array LogLine) (tail : String) : Prop :=
  self.current_index ≠ some k →
    LogLine.debug (α := ℝ) ("Using coordinate operation " ++ (Rs.idx self.items k).name ++ tail) ∈ log

/-- The two ways an answer comes out of `transform`: from the candidate `suggest` chose, or from the fallback. -/
def Answer (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction)
    (r : Gen.engine.Coord ℝ × Array LogLine) : Prop :=
  (∃ k ex inst, self.suggest (self.box_point coord way) ex inst way = some k ∧ Ran self coord way k r.1 ∧ Named self k r.2 "" ∧
      (self.policy = .Error → ex = #[none, none] ∧
        inst = if self.policy = .Warn ∧ ¬ self.warn = true then .InstantiableOnly else .Any)) ∨
  (∃ (k : ℕ) (h : k < self.items.size), self.items[k].grid_free = true ∧
      (∀ j, (hj : j < k) → self.items[j].grid_free = false) ∧ Ran self coord way k r.1 ∧
      Named self k r.2 " as a fallback due to lack of more appropriate operations")

theorem find_first (self : Alternatives ℝ) (p : ℤ × Item ℝ)
    (h : (self.items.mapIdx fun k x => ((k : ℤ), x)).find? (fun x => match x with | (_, item) => item.grid_free) = some p) :
    ∃ (k : ℕ) (hk : k < self.items.size), p = ((k : ℤ), self.items[k]) ∧ self.items[k].grid_free = true ∧
      ∀ j, (hj : j < k) → self.items[j].grid_free = false := by
  obtain ⟨hp, k, hk, e, hn⟩ := Array.find?_eq_some_iff_getElem.mp h
  have hk' : k < self.items.size := by simpa using hk
  rw [Array.getElem_mapIdx] at e
  subst e
  refine ⟨k, hk', rfl, hp, fun j hj => ?_⟩
  have := hn j hj
  rw [Array.getElem_mapIdx] at this
  simpa using this

/-- A candidate put in use since the start has no answer for the point: it was tried and it failed. -/
def Tried (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (after : Alternatives ℝ) : Prop :=
  ∀ k, after.current_index = some k → self.current_index = some k ∨ ∀ y, ¬ Ran self coord way k y

theorem tried_of (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (k : ℤ) (no : ∀ y, ¬ Ran self coord way k y) :
    ∀ after : Alternatives ℝ, after.current = k → Tried self coord way after := by
  rintro after rfl k h
  unfold Alternatives.current_index at h
  dsimp only at h
  split at h
  · cases h; exact .inr no
  · cases h

/-- The point given, when there is one, comes out in one of the two ways. -/
def Right (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction)
    (r : (Except AlternativeError (Gen.engine.Coord ℝ) × Alternatives ℝ) × Array LogLine) : Prop :=
  ∀ y, r.1.1 = .ok y → Answer self coord way (y, r.2)

/-- What the loop keeps from one turn to the next. -/
def Kept (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction)
    (s : Option ((Except AlternativeError (Gen.engine.Coord ℝ) × Alternatives ℝ) × Array LogLine) ×
      Array LogLine × Alternatives ℝ × Instantiability × Array (Option ℤ)) : Prop :=
  s.1 = none ∧ Tried self coord way s.2.2.1 ∧
    (self.policy = .Error → s.2.2.2 = (if self.policy = .Warn ∧ ¬ self.warn = true then .InstantiableOnly else .Any, #[none, none]))

/-- What holds when the loop stops. -/
def Ended (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction)
    (s : Option ((Except AlternativeError (Gen.engine.Coord ℝ) × Alternatives ℝ) × Array LogLine) ×
      Array LogLine × Alternatives ℝ × Instantiability × Array (Option ℤ)) : Prop :=
  match s.1 with
  | some r => Right self coord way r
  | none => Tried self coord way s.2.2.1

theorem transform_from_answer (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (log : Array LogLine)
    (y : Gen.engine.Coord ℝ) (h : (self.transform_from coord way log).1.1 = .ok y) :
    Answer self coord way (y, (self.transform_from coord way log).2) := by
  suffices k : Right self coord way (self.transform_from coord way log) from k y h
  clear h y
  unfold Alternatives.transform_from
  dsimp only
  rw [← Array.forIn_toList]
  refine U7Alternatives.u7_then (Ended self coord way) (Right self coord way) _ _
    (U7Alternatives.u7_loop (Kept self coord way) _ _ _ _ ?_ ?_ ?_) ?_
  · exact ⟨rfl, fun _ h => .inl h, fun _ => rfl⟩
  · rintro ⟨_, s⟩ ⟨rfl, h, -⟩
    exact h
  · rintro retry ⟨_, m, b, inst, ex⟩ ⟨rfl, tried, herr⟩
    dsimp only at tried herr ⊢
    cases hb : self.suggest (self.box_point coord way) ex inst way with
    | none => exact tried
    | some best =>
      have after_failure : (∀ y, ¬ Ran self coord way best y) →
          ∀ after : Alternatives ℝ, after.current = best → Tried self coord way after := fun no => tried_of self coord way best no
      cases hp : (Rs.idx self.items best).pipeline self.grids with
      | none =>
        have got := after_failure (by rintro y ⟨op, h, _⟩; rw [hp] at h; cases h)
        simp only [hp]
        cases hq : self.policy with
        | Error =>
          dsimp only
          repeat' split
          all_goals exact fun _ h => nomatch h
        | _ =>
          have np : self.policy ≠ .Error := by rw [hq]; decide
          dsimp only
          repeat' split
          all_goals first
            | exact got _ rfl
            | exact got _ (U7Alternatives.u7_current (by assumption))
            | exact ⟨rfl, got _ rfl, fun e => absurd e np⟩
            | exact ⟨rfl, got _ (U7Alternatives.u7_current (by assumption)), fun e => absurd e np⟩
      | some op =>
        simp only [hp]
        cases ha : apply op coord way with
        | ok v =>
          have give : ∀ l : Array LogLine, Named self best l "" → ∀ y, (Except.ok v : Except AlternativeError (Gen.engine.Coord ℝ)) = .ok y → Answer self coord way (y, l) := by
            intro l n y e
            cases e
            exact .inl ⟨best, ex, inst, hb, ⟨op, hp, ha⟩, n, fun e => by have := herr e; cases this; exact ⟨rfl, rfl⟩⟩
          have already : ∀ l, b.current_index = some best → Named self best l "" := by
            intro l e c
            rcases tried best e with t | t
            · exact absurd t c
            · exact absurd ⟨op, hp, ha⟩ (t v)
          simp only [ha]
          repeat' split
          all_goals first
            | exact give _ (already _ (not_not.1 (by assumption)))
            | exact give _ (fun _ => by simp [String.append_empty])
        | error e =>
          have got := after_failure (by rintro y ⟨op', h, h'⟩; rw [hp] at h; cases h; rw [ha] at h'; cases h')
          try simp only [ha]
          cases hq : self.policy with
          | Error =>
            dsimp only
            repeat' split
            all_goals first | (cases ‹Except.error _ = Except.ok _›; done) | exact fun _ h => nomatch h
          | _ =>
            have np : self.policy ≠ .Error := by rw [hq]; decide
            dsimp only
            repeat' split
            all_goals first
              | (cases ‹Except.error _ = Except.ok _›; done)
              | (intro _ h; cases h; done)
              | exact got _ rfl
              | exact got _ (U7Alternatives.u7_current (by assumption))
              | exact ⟨rfl, got _ rfl, fun e => absurd e np⟩
              | exact ⟨rfl, got _ (U7Alternatives.u7_current (by assumption)), fun e => absurd e np⟩
  · rintro ⟨ret, m, b, inst, ex⟩ h
    cases ret with
    | some r => exact h
    | none =>
      have tried : Tried self coord way b := h
      simp only
      split
      · next i it hfind =>
        obtain ⟨k, hk, e, free, first⟩ := find_first self _ hfind
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have ek : Rs.idx self.items (k : ℤ) = self.items[k] := by rw [idx_eq _ _ (by simpa using hk)]; simp
        cases hp : (self.items[k]).pipeline self.grids with
        | none =>
          simp only [hp]
          repeat' split
          all_goals exact fun _ h => nomatch h
        | some op =>
          simp only [hp]
          cases ha : apply op coord way with
          | ok v =>
            have ran : Ran self coord way k v := ⟨op, by rw [ek]; exact hp, ha⟩
            simp only [ha]
            split
            · rintro y e
              cases e
              exact .inr ⟨k, hk, free, first, ran, fun _ => by rw [ek]; simp⟩
            · next c =>
              rintro y e
              cases e
              refine .inr ⟨k, hk, free, first, ran, fun n => ?_⟩
              rcases tried k (not_not.1 c) with t | t
              · exact absurd t n
              · exact absurd ran (t _)
          | error e =>
            simp only [ha]
            repeat' split
            all_goals exact fun _ h => nomatch h
      · exact fun _ h => nomatch h

/-- An answer of `transform` is that of the pipeline of one candidate of the list: the one `suggest` chose for the point
(so it covers it), or else the first one that needs no grid; a change of candidate is written in the log. Under the policy
`Error` the only chosen candidate is the first choice: no other one is put in its place after a failure. -/
theorem transform_answer (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (log : Array LogLine)
    (r : Gen.engine.Coord ℝ × Array LogLine) (h : self.transform coord way log = .ok r) : Answer self coord way r := by
  unfold Alternatives.transform at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  cases h
  exact transform_from_answer self coord way log y hy

end ProjModel.Gen.iso19111.alternatives
