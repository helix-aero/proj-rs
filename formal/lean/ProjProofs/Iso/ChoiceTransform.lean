import ProjProofs.Iso.Alternatives
import ProjModel.Gen.iso19111.alternatives.s16

/-! # `iso19111::alternatives`: what `transform` answers for a point -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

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

/-- An answer of `transform` is that of the pipeline of one candidate of the list: the one `suggest` chose for the point
(so it covers it), or else the first one that needs no grid; a change of candidate is written in the log. Under the policy
`Error` the only chosen candidate is the first choice: no other one is put in its place after a failure. -/
theorem transform_answer (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (log : Array LogLine)
    (r : Gen.engine.Coord ℝ × Array LogLine) (h : self.transform coord way log = .ok r) : Answer self coord way r := by
  unfold Alternatives.transform at h
  dsimp only at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have loop : ∀ a, s.1 = some a → Answer self coord way a := by
    refine range_inv_e 0 (2 + 1) (by norm_num) _ s _
      (fun i s => s.1 = none ∧ (self.policy = .Error → i = 0 ∧ s.2.2.2 = #[none, none] ∧
        s.2.2.1 = if self.policy = .Warn ∧ ¬ self.warn = true then .InstantiableOnly else .Any))
      (fun s => ∀ a, s.1 = some a → Answer self coord way a)
      ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩ (fun s hs a ha => by rw [hs.1] at ha; cases ha) ?_ hs
    rintro i ⟨ret, lg, inst, ex⟩ t _ _ ⟨_, herr⟩ hf
    dsimp only at hf herr
    cases hb : self.suggest (self.box_point coord way) ex inst way with
    | none =>
      rw [hb] at hf
      cases hf
      intro a ha
      cases ha
    | some best =>
      rw [hb] at hf
      dsimp only at hf
      repeat' split at hf
      all_goals (try simp only [except_throw, except_bind_error, except_pure] at hf)
      all_goals (try (cases hf; done))
      all_goals cases hf
      all_goals dsimp only
      all_goals first
        | (refine ⟨rfl, fun e => ?_⟩
           exfalso
           revert e
           have h1 : self.policy = .Warn := ‹_›
           rw [h1]; exact fun e => by cases e)
        | (refine ⟨rfl, fun e => ?_⟩
           exfalso
           revert e
           have h1 : self.policy = .Discard := ‹_›
           rw [h1]; exact fun e => by cases e)
        | (intro a ha; cases ha; done)
        | skip
      all_goals
        intro a ha
        cases ha
        refine Or.inl ⟨best, ex, inst, hb, ⟨_, by assumption, by assumption⟩, fun c => ?_,
          fun e => ⟨(herr e).2.1, (herr e).2.2⟩⟩
        first
          | exact absurd (not_not.mp ‹_›) c
          | simp [String.append_empty]
  obtain ⟨ret, lg, inst, ex⟩ := s
  dsimp only at h loop
  cases ret with
  | some a => cases h; exact loop _ rfl
  | none =>
    dsimp only at h
    split at h
    case h_2 => cases h
    case h_1 index item hfind =>
    obtain ⟨k, hk, e, free, first⟩ := find_first self _ hfind
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have ek : Rs.idx self.items (k : ℤ) = self.items[k] := by rw [idx_eq _ _ (by simpa using hk)]; simp
    refine Or.inr ⟨k, hk, free, first, ?_⟩
    repeat' split at h
    all_goals (try simp only [except_throw, except_bind_error, except_pure] at h)
    all_goals (try (cases h; done))
    all_goals
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      cases h
      refine ⟨⟨_, by rw [ek]; assumption, ?_⟩, fun q => ?_⟩
      · revert hc
        cases hd : apply _ coord way with
        | ok v => intro hc; cases hc; rfl
        | error e => intro hc; cases hc
      · first
          | exact absurd (not_not.mp ‹_›) q
          | (rw [ek]
             first
               | (simp; done)
               | (unfold log_failure; simp only [id_run, id_bind]; split <;> simp [Array.mem_push]))

end ProjModel.Gen.iso19111.alternatives
