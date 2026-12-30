import ProjProofs.LemmasC
import ProjProofs.Core.T6GieFile
import ProjModel.Gen.gie

/-! # `gie`: the operation of a test, when a pair of CRS gives several -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.tacticAnalysis.rwaSuggestion false

namespace ProjModel.U8Gie

open ProjModel LotC Gen.iso19111.alternatives

variable {α : Type} [Num α]

/-- The place `i` a list of candidates may answer a point with: the one it suggests for the place of the point, after some were put aside, or the
first one that needs no grid. -/
def u8_chosen (c : Alternatives α) (coord : Gen.engine.Coord α) (way : Gen.proj.Direction) (i : ℤ) : Prop :=
  (∃ aside kind, c.suggest (c.box_point coord way) aside kind way = some i) ∨
    ∃ item, (c.items.mapIdx fun k x => ((k : ℤ), x)).find? (fun e => e.2.grid_free) = some (i, item)

private theorem u8_current (x : Alternatives α) (i : ℤ) (h : x.current_index = some i) : x.current = i := by
  unfold Alternatives.current_index at h
  dsimp only at h
  split at h
  · exact Option.some.inj h
  · cases h

private theorem u8_seq {σ γ : Type} (x : Id σ) (k : σ → Id γ) (Q : σ → Prop) (G : γ → Prop) (h1 : Q (Id.run x)) (h2 : ∀ s, Q s → G (Id.run (k s))) :
    G (Id.run (x >>= k)) := h2 _ h1

private theorem u8_step {σ : Type} (x : Id (ForInStep σ)) (P Q : σ → Prop) (h : ∀ t : ForInStep σ, x = (pure t : Id _) → match t with
    | .done s => Q s
    | .yield s => P s) : (∃ s, x = .done s ∧ Q s) ∨ (∃ s, x = .yield s ∧ P s) := by
  have k := h (Id.run x) rfl
  cases e : Id.run x with
  | done s => rw [e] at k; exact Or.inl ⟨s, e, k⟩
  | yield s => rw [e] at k; exact Or.inr ⟨s, e, k⟩

/-- What a point leaves in the list of candidates, whatever the answer: the list itself does not change; and when the point is answered, the current
candidate is the one that answered, its own operation gives this answer for this point, and it was suggested for the place of the point or is the
first one that needs no grid. -/
theorem u8_transform_from (c : Alternatives α) (coord : Gen.engine.Coord α) (way : Gen.proj.Direction) (log : Array LogLine) :
    (c.transform_from coord way log).1.2.items = c.items ∧
    ∀ r, (c.transform_from coord way log).1.1 = .ok r → u8_chosen c coord way (c.transform_from coord way log).1.2.current ∧
      ∃ op, (Rs.idx c.items (c.transform_from coord way log).1.2.current).pipeline c.grids = some op ∧
        Gen.iso19111.alternatives.apply (α := α) op coord way = .ok r := by
  let Good : ((Except AlternativeError (Gen.engine.Coord α) × Alternatives α) × Array LogLine) → Prop := fun x =>
    x.1.2.items = c.items ∧ ∀ r, x.1.1 = .ok r → u8_chosen c coord way x.1.2.current ∧
      ∃ op, (Rs.idx c.items x.1.2.current).pipeline c.grids = some op ∧ Gen.iso19111.alternatives.apply (α := α) op coord way = .ok r
  show Good (c.transform_from coord way log)
  unfold Alternatives.transform_from
  dsimp only
  refine u8_seq (σ := Option ((Except AlternativeError (Gen.engine.Coord α) × Alternatives α) × Array LogLine) × Array LogLine × Alternatives α ×
    Instantiability × Array (Option ℤ)) _ _ (fun s => s.2.2.1.items = c.items ∧ ∀ a, s.1 = some a → Good a) Good ?_ ?_
  · refine range_inv (σ := Option ((Except AlternativeError (Gen.engine.Coord α) × Alternatives α) × Array LogLine) × Array LogLine ×
      Alternatives α × Instantiability × Array (Option ℤ)) 0 (2 + 1) (by norm_num) _ _ (fun _ s => s.1 = none ∧ s.2.2.1.items = c.items)
      (fun s => s.2.2.1.items = c.items ∧ ∀ a, s.1 = some a → Good a) ?_ ?_ ?_
    · exact ⟨rfl, rfl⟩
    · exact fun s hs => ⟨hs.2, fun a ha => (by rw [hs.1] at ha; cases ha)⟩
    rintro i ⟨ret, lg, x, kind, aside⟩ _ _ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    cases hb : c.suggest (c.box_point coord way) aside kind way with
    | none =>
      refine Or.inl ⟨_, rfl, ?_, ?_⟩
      · exact h2
      · intro a ha; cases ha
    | some best =>
      dsimp only
      have ch : u8_chosen c coord way best := Or.inl ⟨aside, kind, hb⟩
      refine u8_step _ _ _ ?_
      intro t ht
      repeat' split at ht
      all_goals
        cases ht
        dsimp only
        first
          | exact ⟨rfl, h2⟩
          | (refine ⟨h2, fun a ha => ?_⟩
             first
               | (cases ha; done)
               | (cases ha
                  refine ⟨h2, fun r hr => ?_⟩
                  first
                    | (cases hr; done)
                    | (cases hr
                       refine ⟨?_, _, ?_, by assumption⟩
                       · first
                           | exact ch
                           | (have cur := u8_current _ _ (not_not.1 (by assumption))
                              try dsimp only at cur ⊢
                              rw [cur]
                              exact ch)
                       · first
                           | assumption
                           | (have cur := u8_current _ _ (not_not.1 (by assumption))
                              try dsimp only at cur ⊢
                              rw [cur]
                              assumption))))
  · rintro ⟨ret, lg, x, kind, aside⟩ ⟨h2, h1⟩
    dsimp only at h1 h2 ⊢
    cases ret with
    | some a => exact h1 a rfl
    | none =>
      dsimp only
      split
      case h_2 => exact ⟨h2, fun r hr => by cases hr⟩
      case h_1 index item hf =>
      have ch : u8_chosen c coord way index := Or.inr ⟨item, hf⟩
      have it : Rs.idx c.items index = item := by
        obtain ⟨_, k, hk, e, _⟩ := Array.find?_eq_some_iff_getElem.mp hf
        rw [Array.getElem_mapIdx] at e
        have hk' : k < c.items.size := by simpa using hk
        cases e
        rw [idx_eq _ _ (by simpa using hk')]; simp
      repeat' split
      all_goals
        refine ⟨h2, fun r hr => ?_⟩
        first
          | (cases hr; done)
          | (cases hr
             simp only [id_run, id_pure]
             refine ⟨?_, _, ?_, by assumption⟩
             · first
                 | exact ch
                 | (have cur := u8_current _ _ (not_not.1 (by assumption))
                    try dsimp only at cur ⊢
                    rw [cur]
                    exact ch)
             · first
                 | (rw [it]; assumption)
                 | (have cur := u8_current _ _ (not_not.1 (by assumption))
                    try dsimp only at cur ⊢
                    rw [cur, it]
                    assumption))

/-- Which candidate gives the operation of a test, when the tool has several: the operation answered is that of the candidate that the accepted point
was sent through, it answered this point, and it was suggested for its place or is the first one that needs no grid. When the operation of the
candidate was built before, it is the very one that answered the point. A point that is refused gives no operation, each refusal with its own
error; without candidates the operation is the one the test wrote. -/
theorem u8_operation_of (s : Gen.gie.OpState α) :
    (∀ op, s.candidates = none → (Gen.gie.operation_of s = .ok op ↔ s.operation = some op)) ∧
    ∀ c op', s.candidates = some c → Gen.gie.operation_of s = .ok op' →
      ∃ i item op r, Rs.getO c.items i = some item ∧ u8_chosen c s.accepted (if s.inverse = true then .Inverse else .Forward) i ∧
        item.pipeline c.grids = some op ∧
        Gen.iso19111.alternatives.apply (α := α) op s.accepted (if s.inverse = true then .Inverse else .Forward) = .ok r ∧
        item.pipeline none = some op' ∧ (∀ held, item.operation = some held → op' = op) := by
  constructor
  · intro op h
    unfold Gen.gie.operation_of
    rw [h]
    dsimp only
    cases s.operation with
    | none => exact ⟨fun k => (by cases k), fun k => (by cases k)⟩
    | some o => exact ⟨fun k => (by cases k; rfl), fun k => (by cases k; rfl)⟩
  · intro c op' h h'
    unfold Gen.gie.operation_of at h'
    rw [h] at h'
    dsimp only at h'
    generalize (if s.inverse = true then Gen.proj.Direction.Inverse else Gen.proj.Direction.Forward) = way at h' ⊢
    obtain ⟨h1, h2⟩ := u8_transform_from c s.accepted way #[]
    generalize c.transform_from s.accepted way #[] = x at h' h1 h2
    obtain ⟨⟨answer, after⟩, lg⟩ := x
    dsimp only at h' h1 h2
    obtain ⟨r, h3, h4⟩ := bind_eq_ok h'
    cases answer with
    | error e => cases h3
    | ok r =>
      obtain ⟨ch, op, h5, h6⟩ := h2 r rfl
      have h4 : (after.current_item).bind (fun item => item.pipeline none) = some op' := by
        revert h4
        cases (after.current_item).bind (fun item => item.pipeline none) with
        | none => intro k; cases k
        | some o => intro k; cases k; rfl
      obtain ⟨item, h7, h8⟩ := Option.bind_eq_some_iff.1 h4
      unfold Alternatives.current_item at h7
      obtain ⟨i, h9, h10⟩ := Option.bind_eq_some_iff.1 h7
      have cur := u8_current _ _ h9
      subst cur
      rw [h1] at h10
      have it : Rs.idx c.items after.current = item := by
        unfold Rs.getO at h10
        obtain ⟨hk, e⟩ := Array.getElem?_eq_some_iff.1 h10
        rw [idx_eq _ _ hk, e]
      rw [it] at h5
      refine ⟨after.current, item, op, r, h10, ch, h5, h6, h8, fun held e => ?_⟩
      unfold Item.pipeline at h5 h8
      rw [e] at h5 h8
      exact Option.some.inj (h8.symm.trans h5)

/-- The report of a test file under a million lines. The tests passed, failed and skipped are together as many as the `expect` and the `roundtrip`
commands of the file, each counted once; and a file without a command, such as one with no section, reports nothing: three zeros and no note. -/
theorem u8_run_text (text : String) (config : Gen.gie.Config) (h : (Rs.lines text).size < 1000000) :
    ((Gen.gie.run_text (α := α) text config).counts.passed + (Gen.gie.run_text (α := α) text config).counts.failed +
      (Gen.gie.run_text (α := α) text config).counts.skipped =
        (((T6GieFile.t6_commands α false false none none (Rs.lines text).toList).filter T6GieFile.t6_counted).length : ℤ)) ∧
    (T6GieFile.t6_commands α false false none none (Rs.lines text).toList = [] →
      (Gen.gie.run_text (α := α) text config).counts = ⟨0, 0, 0⟩ ∧ (Gen.gie.run_text (α := α) text config).notes = #[]) := by
  refine ⟨T6GieFile.t6_run_gie_counts text config h, fun e => ?_⟩
  have k := T6GieFile.t6_run_gie (α := α) text config h
  rw [e] at k
  exact ⟨congrArg Prod.fst k, congrArg Prod.snd k⟩

end ProjModel.U8Gie
