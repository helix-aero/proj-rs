import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.alternatives.s16

/-! # `iso19111::alternatives`: the operation of a point -/

set_option linter.unusedSimpArgs false

namespace ProjModel.U7Alternatives

open ProjModel Gen.iso19111.alternatives

local notation "Coord" => Gen.engine.Coord
local notation "Way" => Gen.proj.Direction

variable {α : Type} [Num α]

/-- What a turn of a loop leaves: `I` when it goes on, `D` when it stops. -/
def Next {σ : Type} (I D : σ → Prop) (r : Id (ForInStep σ)) : Prop :=
  match Id.run r with
  | .yield t => I t
  | .done t => D t

theorem u7_loop {ι σ : Type} (I D : σ → Prop) (l : List ι) (f : ι → σ → Id (ForInStep σ)) (s : σ) (h0 : I s) (hID : ∀ s, I s → D s)
    (step : ∀ i s, I s → Next I D (f i s)) : D (Id.run (forIn l s f)) := by
  induction l generalizing s with
  | nil => exact hID s h0
  | cons i l ih =>
    rw [List.forIn_cons]
    have := step i s h0
    unfold Next at this
    change D (Id.run (match Id.run (f i s) with | .done b => pure b | .yield b => forIn l b f))
    generalize Id.run (f i s) = r at this
    cases r with
    | done b => exact this
    | yield b => exact ih b this

/-- The second log is the first one with lines added at its end. -/
def Grows (l m : Array LogLine) : Prop := ∃ more, m = l ++ more

theorem Grows.push {l m : Array LogLine} (h : Grows l m) (x : LogLine) : Grows l (m.push x) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n.push x, by simp⟩

theorem Grows.failure {l m : Array LogLine} (h : Grows l m) (op : Gen.engine.Operation α) (x : Coord α) (w : Way) :
    Grows l (log_failure op x w m) := by
  unfold log_failure
  simp only [Id.run, pure]
  split
  · exact h.push _
  · exact h

/-- Nothing but the candidate in use, the pending warning and the last failure differs; no warning becomes pending. -/
def Same (a b : Alternatives α) : Prop :=
  (b.items = a.items ∧ b.grids = a.grids ∧ b.policy = a.policy ∧ b.source_axes = a.source_axes ∧ b.target_axes = a.target_axes ∧
    b.first_axis = a.first_axis ∧ b.creation = a.creation ∧ b.forward_index = a.forward_index ∧ b.inverse_index = a.inverse_index) ∧
  (b.warn = true → a.warn = true)

/-- The candidate is one that `suggest` gives for the point. -/
def Suggested (a : Alternatives α) (x : Coord α) (w : Way) (i : ℤ) : Prop :=
  ∃ excluded kind, a.suggest (a.box_point x w) excluded kind w = some i

/-- The candidate is the first one that names no grid. -/
def Last (a : Alternatives α) (i : ℤ) : Prop :=
  0 ≤ i ∧ i < a.items.size ∧ (Rs.idx a.items i).grid_free = true ∧ ∀ j, 0 ≤ j → j < i → (Rs.idx a.items j).grid_free = false

/-- The candidate has an operation and this is what it answers for the point. -/
def Answers (a : Alternatives α) (x : Coord α) (w : Way) (i : ℤ) (r : Except Gen.engine.TransformError (Coord α)) : Prop :=
  ∃ op, (Rs.idx a.items i).pipeline a.grids = some op ∧ apply op x w = r

/-- What each result says of the candidate in use after it. -/
def Reason (a : Alternatives α) (x : Coord α) (w : Way) (after : Alternatives α) : Except AlternativeError (Coord α) → Prop
  | .ok y => (Suggested a x w after.current ∨ Last a after.current) ∧ Answers a x w after.current (.ok y)
  | .error .Network => Suggested a x w after.current ∧ Answers a x w after.current (.error .NetworkUnavailable)
  | .error (.MissingGrid text) => a.policy = .Error ∧ a.suggest (a.box_point x w) #[none, none] .Any w = some after.current ∧
      text = (Rs.idx a.items after.current).grid_message ∧
      ((Rs.idx a.items after.current).pipeline a.grids = none ∨ ∃ e, e ≠ .NetworkUnavailable ∧ Answers a x w after.current (.error e))
  | .error .NoOperation => (∀ i : ℤ, 0 ≤ i → i < a.items.size → (Rs.idx a.items i).grid_free = false) ∨ Last a after.current ∧
      ((Rs.idx a.items after.current).pipeline a.grids = none ∨ Answers a x w after.current (.error .NonFinite))
  | .error (.Fallback e) => Last a after.current ∧ e ≠ .NonFinite ∧ Answers a x w after.current (.error e)

theorem u7_current {b : Alternatives α} {i : ℤ} (h : ¬ b.current_index ≠ some i) : b.current = i := by
  rw [ne_eq, not_not] at h
  unfold Alternatives.current_index at h
  dsimp only at h
  split at h
  · exact Option.some.inj h
  · cases h

local macro "u7_grows" : tactic => `(tactic| repeat first | assumption | apply Grows.push | apply Grows.failure)

theorem u7_then {σ γ : Type} (D : σ → Prop) (Q : γ → Prop) (p : Id σ) (k : σ → Id γ) (h1 : D (Id.run p))
    (h2 : ∀ s, D s → Q (Id.run (k s))) : Q (Id.run (p >>= k)) := h2 _ h1

/-- The candidate is at hand. -/
def Good (a : Alternatives α) (x : Coord α) (w : Way) (log : Array LogLine)
    (r : (Except AlternativeError (Coord α) × Alternatives α) × Array LogLine) : Prop :=
  Reason a x w r.1.2 r.1.1 ∧ Same a r.1.2 ∧ Grows log r.2

theorem u7_free (items : Array (Item α)) :
    match (items.mapIdx fun k x => ((k : Int), x)).find? (fun x => x.2.grid_free) with
    | some (i, it) => 0 ≤ i ∧ i < items.size ∧ it = Rs.idx items i ∧ it.grid_free = true ∧
        ∀ j : ℤ, 0 ≤ j → j < i → (Rs.idx items j).grid_free = false
    | none => ∀ i : ℤ, 0 ≤ i → i < items.size → (Rs.idx items i).grid_free = false := by
  split
  · next i it h =>
    obtain ⟨h1, k, hk, h2, h3⟩ := Array.find?_eq_some_iff_getElem.1 h
    simp only [Array.getElem_mapIdx, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hk' : k < items.size := by simpa using hk
    refine ⟨by omega, by omega, ?_, h1, ?_⟩
    · rw [LotC.idx_eq _ _ (by simpa using hk')]; simp
    · intro j j0 j1
      have := h3 j.toNat (by omega)
      rw [LotC.idx_eq _ _ (by omega)]
      simpa using this
  · next h =>
    intro i i0 i1
    have lt : i.toNat < items.size := by omega
    have := Array.find?_eq_none.1 h ((i.toNat : ℤ), items[i.toNat]) (Array.mem_mapIdx.2 ⟨i.toNat, lt, rfl⟩)
    rw [LotC.idx_eq _ _ lt]
    simpa using this

/-- What holds between two tries. -/
def Between (a : Alternatives α) (log : Array LogLine) (s : Option ((Except AlternativeError (Coord α) × Alternatives α) × Array LogLine) ×
    Array LogLine × Alternatives α × Instantiability × Array (Option ℤ)) : Prop :=
  s.1 = none ∧ Same a s.2.2.1 ∧ Grows log s.2.1 ∧ (a.policy = .Error → s.2.2.2 = (.Any, #[none, none]))

/-- What holds when the tries stop. -/
def Stopped (a : Alternatives α) (x : Coord α) (w : Way) (log : Array LogLine)
    (s : Option ((Except AlternativeError (Coord α) × Alternatives α) × Array LogLine) ×
      Array LogLine × Alternatives α × Instantiability × Array (Option ℤ)) : Prop :=
  match s.1 with
  | some r => Good a x w log r
  | none => Same a s.2.2.1 ∧ Grows log s.2.1

local macro "u7_leaf" got:ident : tactic => `(tactic| first
  | exact ⟨$got _ rfl, ⟨by assumption, by assumption⟩, by u7_grows⟩
  | exact ⟨$got _ (u7_current (by assumption)), ⟨by assumption, by assumption⟩, by u7_grows⟩
  | exact ⟨⟨by assumption, by assumption⟩, by u7_grows⟩
  | exact ⟨⟨by assumption, fun h => nomatch h⟩, by u7_grows⟩
  | exact ⟨rfl, ⟨by assumption, by assumption⟩, by u7_grows, fun e => absurd e (by assumption)⟩
  | exact ⟨rfl, ⟨by assumption, fun h => nomatch h⟩, by u7_grows, fun e => absurd e (by assumption)⟩)

set_option maxHeartbeats 2000000 in
/-- Every result, for every list, point and log. A point is given only by the operation of the candidate in use afterwards, which `suggest` gave for this point or which is the
first one that names no grid; the error `Network` comes from a suggested candidate whose grid the network did not give; `MissingGrid`, only under `ONLY_BEST=YES`, is the
message of the very first suggestion, whose operation is absent or failed; `Fallback` and `NoOperation` speak of the first candidate that names no grid, or say that there is
none. Nothing but the candidate in use, the pending warning and the last failure changes, no warning becomes pending, and the log only grows at its end. -/
theorem u7_transform_from (a : Alternatives α) (x : Coord α) (w : Way) (log : Array LogLine) :
    Good a x w log (a.transform_from x w log) := by
  unfold Alternatives.transform_from
  dsimp only
  rw [← Array.forIn_toList]
  refine u7_then (Stopped a x w log) (Good a x w log) _ _ (u7_loop (Between a log) _ _ _ _ ?_ ?_ ?_) ?_
  · refine ⟨rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id⟩, ⟨#[], by simp⟩, ?_⟩
    intro h
    rw [h]
    rfl
  · rintro ⟨_, s⟩ ⟨rfl, h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro retry ⟨_, m, b, kind, excluded⟩ ⟨rfl, ⟨h1, hw⟩, h2, h3⟩
    dsimp only at h1 h2 h3 hw ⊢
    cases hb : a.suggest (a.box_point x w) excluded kind w with
    | none => exact ⟨⟨h1, hw⟩, h2⟩
    | some best =>
      have sug : Suggested a x w best := ⟨_, _, hb⟩
      have missing : ∀ after : Alternatives α, after.current = best → a.policy = .Error →
          ((Rs.idx a.items best).pipeline a.grids = none ∨ ∃ e, e ≠ .NetworkUnavailable ∧ Answers a x w best (.error e)) →
          Reason a x w after (.error (.MissingGrid (Rs.idx a.items best).grid_message)) := by
        rintro after rfl hq ho
        have := h3 hq
        cases this
        exact ⟨hq, hb, rfl, ho⟩
      cases hp : (Rs.idx a.items best).pipeline a.grids with
      | none =>
        have got := fun after h q => missing after h q (.inl hp)
        simp only [hp]
        cases hq : a.policy with
        | Error =>
          have got := fun after h => got after h hq
          dsimp only
          repeat' split
          all_goals u7_leaf got
        | _ =>
          have np : a.policy ≠ .Error := by rw [hq]; decide
          dsimp only
          repeat' split
          all_goals u7_leaf got
      | some op =>
        simp only [hp]
        cases ha : apply op x w with
        | ok y =>
          have got : ∀ after : Alternatives α, after.current = best → Reason a x w after (.ok y) := by
            rintro after rfl; exact ⟨.inl sug, op, hp, ha⟩
          simp only [ha]
          repeat' split
          all_goals u7_leaf got
        | error e =>
          by_cases he : e = .NetworkUnavailable
          · subst he
            have got : ∀ after : Alternatives α, after.current = best → Reason a x w after (.error .Network) := by
              rintro after rfl; exact ⟨sug, op, hp, ha⟩
            simp only [ha]
            repeat' split
            all_goals u7_leaf got
          · have got := fun after h q => missing after h q (.inr ⟨e, he, op, hp, ha⟩)
            simp only [ha]
            cases hq : a.policy with
            | Error =>
              have got := fun after h => got after h hq
              dsimp only
              repeat' split
              all_goals first | exact absurd rfl he | u7_leaf got
            | _ =>
              have np : a.policy ≠ .Error := by rw [hq]; decide
              dsimp only
              repeat' split
              all_goals first | exact absurd rfl he | u7_leaf got
  · rintro ⟨ret, m, b, kind, excluded⟩ h
    cases ret with
    | some r => exact h
    | none =>
      obtain ⟨⟨h1, hw⟩, h2⟩ := h
      dsimp only at h1 hw h2
      have free := u7_free a.items
      simp only
      split
      · next i it hf =>
        rw [hf] at free
        obtain ⟨f0, f1, rfl, f2, f3⟩ := free
        have last : Last a i := ⟨f0, f1, f2, f3⟩
        cases hp : (Rs.idx a.items i).pipeline a.grids with
        | none =>
          have got : ∀ after : Alternatives α, after.current = i → Reason a x w after (.error .NoOperation) := by
            rintro after rfl; exact .inr ⟨last, .inl hp⟩
          simp only [hp]
          repeat' split
          all_goals u7_leaf got
        | some op =>
          simp only [hp]
          cases ha : apply op x w with
          | ok y =>
            have got : ∀ after : Alternatives α, after.current = i → Reason a x w after (.ok y) := by
              rintro after rfl; exact ⟨.inr last, op, hp, ha⟩
            simp only [ha]
            repeat' split
            all_goals u7_leaf got
          | error e =>
            by_cases he : e = .NonFinite
            · subst he
              have got : ∀ after : Alternatives α, after.current = i → Reason a x w after (.error .NoOperation) := by
                rintro after rfl; exact .inr ⟨last, .inr ⟨op, hp, ha⟩⟩
              simp only [ha, ↓reduceIte]
              repeat' split
              all_goals u7_leaf got
            · have got : ∀ after : Alternatives α, after.current = i → Reason a x w after (.error (.Fallback e)) := by
                rintro after rfl; exact ⟨last, he, op, hp, ha⟩
              simp only [ha, he, ↓reduceIte]
              repeat' split
              all_goals u7_leaf got
      · next hf =>
        have none_free : ∀ i : ℤ, 0 ≤ i → i < a.items.size → (Rs.idx a.items i).grid_free = false := by
          cases hc : (a.items.mapIdx fun k x => ((k : Int), x)).find? (fun x => x.2.grid_free) with
          | none => rw [hc] at free; exact free
          | some r => exact absurd hc (hf r.1 r.2)
        exact ⟨.inl none_free, ⟨h1, hw⟩, h2⟩

end ProjModel.U7Alternatives
