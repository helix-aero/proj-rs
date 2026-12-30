import ProjProofs.LemmasC
import ProjModel.Gen.proj_info.s00
import ProjModel.Gen.proj_info.s02
import ProjModel.Gen.proj_info.s16

/-! # `proj_info`: the text of the parameters read from a definition -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Info
open ProjModel ProjModel.Gen.proj_info LotC

variable {α : Type} [Num α]

theorem ok_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) : ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- `apply_datum`: without `datum=` the items stay; with one, its line of the table is found, and its ellipsoid and its
parameters are added at the end, in this order. Nothing is removed. -/
theorem n3_apply_datum (items r : Array String) (h : apply_datum (α := α) items = .ok r) :
    (r = items ∧ ∀ i ∈ items, Rs.stripPrefix i (Rs.pStr "datum=") = none) ∨
      ∃ d ∈ PROJ_DATUMS (α := α), ∃ i ∈ items, Rs.stripPrefix i (Rs.pStr "datum=") = some d.1 ∧
        r = items ++ #["ellps=" ++ d.2.2, d.2.1] := by
  unfold apply_datum at h
  simp only [Option.map_id_fun', id_eq] at h
  cases e : items.findSome? (fun i => Rs.stripPrefix i (Rs.pStr "datum=")) with
  | none =>
    rw [e] at h
    cases h
    exact .inl ⟨rfl, by simpa using e⟩
  | some n =>
    rw [e] at h
    obtain ⟨d, hd, h⟩ := ok_bind h
    split at h
    · cases h
    · cases h
      right
      unfold Rs.okOr at hd
      split at hd
      · rename_i v hv
        obtain rfl : v = d := by cases hd; rfl
        have m := Array.mem_of_find?_eq_some hv
        have q := Array.find?_some hv
        obtain ⟨i, hi, hs⟩ := Array.exists_of_findSome?_eq_some e
        refine ⟨v, m, i, hi, ?_, by apply Array.toList_inj.mp; simp⟩
        rw [hs]; exact congrArg some (of_decide_eq_true q).symm
      · cases hd

/-- `raw_tokens`: the text holds the items given, in their order, then what a datum adds; it always tells the shape of the Earth, or
says `no_defs`: with neither, `ellps=GRS80` comes last. -/
theorem n3_raw_tokens (items : Array String) (t : String) (h : raw_tokens (α := α) items = .ok t) :
    ∃ more, t = Rs.join (items ++ more) " " ∧ (has_no_defs (α := α) (items ++ more) = true ∨ has_shape (α := α) (items ++ more) = true) := by
  unfold raw_tokens at h
  obtain ⟨r, hr, h⟩ := ok_bind h
  have p : ∃ m, r = items ++ m := by
    rcases n3_apply_datum items r hr with ⟨e, -⟩ | ⟨d, -, i, -, -, e⟩
    · exact ⟨#[], by simp [e]⟩
    · exact ⟨_, e⟩
  obtain ⟨m, rfl⟩ := p
  dsimp only at h
  split at h
  · cases h
    refine ⟨m.push "ellps=GRS80", by simp, .inr ?_⟩
    unfold has_shape
    rw [Array.append_push, Array.any_push]
    rw [Bool.or_eq_true]
    right
    decide
  · rename_i c
    cases h
    refine ⟨m, rfl, ?_⟩
    by_cases a : has_no_defs (α := α) (items ++ m) = true
    · exact .inl a
    · exact .inr (Classical.byContradiction fun b => c ⟨a, b⟩)

/-- `pipeline_definition`: an answer comes only from a text that starts with `proj=pipeline` and has a step. It is the text itself, its
words without `+`, unless the pipeline has one step, no global parameter and no direction asked: then the text of that step alone. -/
theorem n3_pipeline_definition (text t : String) (h : pipeline_definition (α := α) text = .ok t) :
    let tokens := (Rs.words text).map (fun (token : String) => (Rs.stripPrefix token (Rs.pChar '+')).getD token)
    Rs.getO tokens 0 = some "proj=pipeline" ∧ (split_steps (α := α) tokens).size ≠ 0 ∧
      (t = Rs.join tokens " " ∨ ∃ only, split_steps (α := α) tokens = #[only] ∧ keeps_pipeline (α := α) only = false ∧
        raw_tokens (α := α) (only.filter fun item => decide (item ≠ "type=crs")) = .ok t) := by
  unfold pipeline_definition at h
  intro tokens
  simp only [Option.map_id_fun', id_eq] at h
  change (if Rs.getO tokens 0 ≠ some "proj=pipeline" then _ else _) = _ at h
  split at h
  · cases h
  · rename_i c
    refine ⟨not_not.mp c, ?_⟩
    change (if (split_steps (α := α) tokens).size = 1 ∧ _ then _ else _) = _ at h
    split at h
    · rename_i d
      refine ⟨by rw [d.1]; decide, .inr ⟨Rs.idx (split_steps (α := α) tokens) 0, ?_, by simpa using d.2.2, h⟩⟩
      obtain ⟨x, hx⟩ := Array.size_eq_one_iff.mp d.1
      rw [hx]; rfl
    · split at h
      · cases h
      · rename_i d
        cases h
        exact ⟨d, .inl rfl⟩

/-- One token of `split_steps`: the steps, the one being read, and whether `step` was met. -/
def turn (token : String) (s : Array (Array String) × Array String × Bool) : ForInStep (Array (Array String) × Array String × Bool) :=
  if token = "step" then
    if s.2.2 = true ∧ ¬ s.2.1.isEmpty = true then .yield (s.1.push s.2.1, default, true) else .yield (s.1, s.2.1, true)
  else if s.2.2 = true then .yield (s.1, s.2.1.push token, s.2.2) else .yield (s.1, s.2.1, s.2.2)

theorem split_eq (tokens : Array String) : split_steps (α := α) tokens =
    (let r : Array (Array String) × Array String × Bool :=
        Id.run (forIn (Rs.slice tokens 1 (Int.ofNat tokens.size)).toList (#[], #[], false) (fun t s => (turn t s : Id _)));
      if ¬ r.2.1.isEmpty = true then r.1.push r.2.1 else r.1) := by
  unfold split_steps
  simp only [id_run, id_pure, id_bind, Array.forIn_toList]
  rfl

theorem split_loop (l : List String) : ∀ (st : Array (Array String)) (cur : Array String) (seen : Bool),
    (seen = false → cur = #[]) → (∀ x ∈ st, x ≠ #[] ∧ "step" ∉ x) → "step" ∉ cur →
    let r : Array (Array String) × Array String × Bool := Id.run (forIn l (st, cur, seen) (fun t s => (turn t s : Id _)))
    (∀ x ∈ r.1, x ≠ #[] ∧ "step" ∉ x) ∧ "step" ∉ r.2.1 ∧
      r.1.flatten.toList ++ r.2.1.toList = st.flatten.toList ++ cur.toList ++
        (if seen = true then l else l.dropWhile fun t => decide (t ≠ "step")).filter fun t => decide (t ≠ "step") := by
  induction l with
  | nil => intro st cur seen h1 h2 h3; exact ⟨h2, h3, by simp⟩
  | cons t l ih =>
    intro st cur seen h1 h2 h3
    rw [List.forIn_cons]
    by_cases e : t = "step"
    · subst e
      by_cases c : seen = true ∧ ¬ cur.isEmpty = true
      · have k : (turn "step" (st, cur, seen)) = .yield (st.push cur, #[], true) := by unfold turn; rw [ite_eq_left rfl, ite_eq_left c]; rfl
        rw [k]
        have := ih (st.push cur) #[] true (by simp) (by
          intro x hx
          rcases Array.mem_push.mp hx with hx | rfl
          · exact h2 x hx
          · exact ⟨by simpa using c.2, h3⟩) (by simp)
        refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
        simp [c.1]
      · have k : (turn "step" (st, cur, seen)) = .yield (st, cur, true) := by unfold turn; rw [ite_eq_left rfl, ite_eq_right c]
        rw [k]
        have := ih st cur true (by simp) h2 h3
        refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
        cases seen <;> simp
    · cases seen with
      | true =>
        have k : (turn t (st, cur, true)) = .yield (st, cur.push t, true) := by unfold turn; rw [ite_eq_right e]; rfl
        rw [k]
        have := ih st (cur.push t) true (by simp) h2 (by simp [h3, Ne.symm e])
        refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
        simp [e]
      | false =>
        have k : (turn t (st, cur, false)) = .yield (st, cur, false) := by unfold turn; rw [ite_eq_right e]; rfl
        rw [k]
        have := ih st cur false h1 h2 h3
        refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
        simp [e]

/-- **`split_steps` loses nothing**: no step is empty nor holds the word `step`, and the steps put end to end are the words that
follow the first `step`, in their order, without the words `step`. What comes before is the head and the global parameters. -/
theorem n3_split_steps (tokens : Array String) :
    (∀ x ∈ split_steps (α := α) tokens, x ≠ #[] ∧ "step" ∉ x) ∧
      (split_steps (α := α) tokens).flatten.toList =
        ((Rs.slice tokens 1 (Int.ofNat tokens.size)).toList.dropWhile fun t => decide (t ≠ "step")).filter fun t => decide (t ≠ "step") := by
  rw [split_eq]
  obtain ⟨h1, h2, h3⟩ := split_loop (Rs.slice tokens 1 (Int.ofNat tokens.size)).toList #[] #[] false (by simp) (by simp) (by simp)
  revert h1 h2 h3
  generalize (Id.run (forIn (Rs.slice tokens 1 (Int.ofNat tokens.size)).toList ((#[], #[], false) : Array (Array String) × Array String × Bool)
    (fun t s => (turn t s : Id _)))) = r
  intro h1 h2 h3
  obtain ⟨a, b, c⟩ := r
  simp only [Bool.false_eq_true, ite_false] at h3 ⊢
  split
  · rename_i e
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Array.mem_push.mp hx with hx | rfl
      · exact h1 x hx
      · exact ⟨by simpa using e, h2⟩
    · exact Eq.trans (by simp) (h3.trans (by simp))
  · rename_i e
    refine ⟨h1, ?_⟩
    have : b = #[] := by simpa using e
    subst this
    exact Eq.trans (by simp) (h3.trans (by simp))

/-- A word without its `+`. -/
def bare (token : String) : String := (Rs.stripPrefix token (Rs.pChar '+')).getD token

def initTurn (token : String) (s : Option (Option String) × Option String) : ForInStep (Option (Option String) × Option String) :=
  match Rs.stripPrefix (bare token) (Rs.pStr "init=") with
  | some rest => if s.2.isSome = true then .done (some none, s.2) else .yield (none, some rest)
  | _ => if bare token ≠ "no_defs" then .done (some none, s.2) else .yield (none, s.2)

theorem init_eq (text : String) : lone_init (α := α) text =
    (let r : Option (Option String) × Option String :=
        Id.run (forIn (Rs.words text).toList (none, none) (fun t s => (initTurn t s : Id _)));
      match r.1 with | some r => r | none => r.2) := by
  unfold lone_init
  simp only [id_run, id_pure, id_bind, Array.forIn_toList]
  have b : ∀ (F G : String → Option (Option String) × Option String → Id (ForInStep (Option (Option String) × Option String))),
      (∀ t s, F t s = G t s) → (forIn (Rs.words text) (none, none) F : Id _) = forIn (Rs.words text) (none, none) G := by
    intro F G h
    rw [show F = G from funext fun t => funext fun s => h t s]
  rw [b _ (fun t s => initTurn t s)]
  · generalize (forIn (Rs.words text) ((none, none) : Option (Option String) × Option String) _ : Id _) = r
    obtain ⟨x, y⟩ := r
    cases x <;> rfl
  · intro t s
    unfold initTurn bare
    split <;> split <;> simp_all

theorem init_loop (l : List String) : ∀ (s : Option String) (rest : String),
    (let r : Option (Option String) × Option String := Id.run (forIn l (none, s) (fun t s => (initTurn t s : Id _)))
     (match r.1 with | some r => r | none => r.2) = some rest) →
    (s = some rest ∧ ∀ t ∈ l, bare t = "no_defs") ∨
      (s = none ∧ ∃ a t b, l = a ++ t :: b ∧ Rs.stripPrefix (bare t) (Rs.pStr "init=") = some rest ∧ ∀ u ∈ a ++ b, bare u = "no_defs") := by
  induction l with
  | nil => intro s rest h; exact .inl ⟨h, by simp⟩
  | cons t l ih =>
    intro s rest h
    rw [List.forIn_cons] at h
    cases e : Rs.stripPrefix (bare t) (Rs.pStr "init=") with
    | some x =>
      cases s with
      | some y => 
        have k : initTurn t (none, some y) = .done (some none, some y) := by unfold initTurn; rw [e]; rfl
        rw [k] at h; cases h
      | none =>
        have k : initTurn t (none, none) = .yield (none, some x) := by unfold initTurn; rw [e]; rfl
        rw [k] at h
        rcases ih _ _ h with ⟨h1, h2⟩ | ⟨h1, -⟩
        · cases h1; exact .inr ⟨rfl, [], t, l, rfl, e, by simpa using h2⟩
        · cases h1
    | none =>
      by_cases c : bare t = "no_defs"
      · have k : initTurn t (none, s) = .yield (none, s) := by unfold initTurn; rw [e]; simp [c]
        rw [k] at h
        rcases ih _ _ h with ⟨h1, h2⟩ | ⟨h1, a, u, b, rfl, h3, h4⟩
        · exact .inl ⟨h1, by simpa [c] using h2⟩
        · exact .inr ⟨h1, t :: a, u, b, rfl, h3, by simpa [c] using h4⟩
      · have k : initTurn t (none, s) = .done (some none, s) := by unfold initTurn; rw [e]; simp [c]
        rw [k] at h; cases h

/-- `lone_init`: it answers `AUTH:CODE` only for a text with one word `init=AUTH:CODE`, all the others being `no_defs`: a text
with any other parameter, or with a second `init=`, is not read as a lone one. -/
theorem n3_lone_init (text rest : String) (h : lone_init (α := α) text = some rest) :
    ∃ a t b, (Rs.words text).toList = a ++ t :: b ∧ Rs.stripPrefix (bare t) (Rs.pStr "init=") = some rest ∧
      ∀ u ∈ a ++ b, bare u = "no_defs" := by
  rw [init_eq] at h
  rcases init_loop _ _ _ h with ⟨h, -⟩ | ⟨-, h⟩
  · cases h
  · exact h

/-- `operation_definition`, on a definition that is not a lone `init=` and whose parameters are known: the text is the parameters
that were read, in their order, and only them; an unknown datum among them is refused. -/
theorem n3_operation_definition (text t : String) (ps : Array Gen.engine.ParamUse) (hi : lone_init (α := α) text = none) (hp : ps ≠ #[])
    (h : operation_definition (α := α) text ps = .ok t) :
    t = Rs.join ((ps.filter fun p => p.used).map fun p => p.text) " " ∧
      ∀ n, ((ps.filter fun p => p.used).map fun p => p.text).findSome? (fun i => Rs.stripPrefix i (Rs.pStr "datum=")) = some n →
        ∃ d ∈ PROJ_DATUMS (α := α), d.1 = n := by
  unfold operation_definition at h
  rw [hi] at h
  have e : ¬ ps.isEmpty = true := by simpa using hp
  dsimp only at h
  rw [ite_eq_right e] at h
  split at h
  · rename_i n hn
    split at h
    · cases h
    · rename_i c
      cases h
      refine ⟨rfl, fun m hm => ?_⟩
      have : n = m := by rw [hn] at hm; exact Option.some.inj hm
      subst this
      obtain ⟨d, hd, e⟩ := Array.any_eq_true'.mp (not_not.mp c)
      exact ⟨d, hd, of_decide_eq_true e⟩
  · rename_i hn
    cases h
    refine ⟨rfl, fun m hm => ?_⟩
    exact absurd hm (hn m)

end ProjModel.N3Info
