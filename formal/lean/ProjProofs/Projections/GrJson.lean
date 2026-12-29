import ProjProofs.Reals
import ProjModel.Gen.projections.models.json

/-! # The JSON reader of the model files: it moves forward, keeps the text, bounds the nesting, refuses what follows -/

namespace ProjModel.Gen.projections.models.json.GrJson

open ProjModel ProjModel.Gen.projections.models.json

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

variable {α : Type} [Num α]

/-! ## Running a program step by step -/

def W {β : Type} (x : Id β) (Q : β → Prop) : Prop := Q (Id.run x)

theorem W.pure {β : Type} {Q : β → Prop} {a : β} (h : Q a) : W (Pure.pure a) Q := h

theorem W.bind {β γ : Type} {x : Id β} {k : β → Id γ} (R : β → Prop) {Q : γ → Prop} (h : W x R)
    (hk : ∀ b, R b → W (k b) Q) : W (x >>= k) Q := hk _ h

theorem W.ite {β : Type} {c : Prop} [Decidable c] {a b : Id β} {Q : β → Prop} (ha : c → W a Q) (hb : ¬ c → W b Q) :
    W (if c then a else b) Q := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- What a step of a loop leaves: `I` to go on, `D` to stop. -/
def Step {σ : Type} (I D : σ → Prop) : ForInStep σ → Prop
  | .yield s => I s
  | .done s => D s

theorem W.loop {σ : Type} (n : Nat) (f : Nat → σ → Id (ForInStep σ)) (I D : σ → Prop) (init : σ) (h0 : I init)
    (step : ∀ k s, I s → W (f k s) (Step I D)) : W (forIn [0:n] init f) (fun s => I s ∨ D s) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = l
  induction l generalizing init with
  | nil => exact Or.inl h0
  | cons a l ih =>
    rw [List.forIn_cons]
    have := step a init h0
    refine W.bind (Step I D) this (fun r hr => ?_)
    cases r with
    | done s => exact Or.inr hr
    | yield s => exact ih s hr

/-! ## White space, one byte, a word -/

theorem skip_ok (p : Parser) : (Parser.skip (α := α) p).bytes = p.bytes ∧ p.index ≤ (Parser.skip (α := α) p).index := by
  unfold Parser.skip
  change W _ (fun q : Parser => q.bytes = p.bytes ∧ p.index ≤ q.index)
  dsimp only
  refine W.bind _ (W.loop Rs.loopFuel _ (fun q : Parser => q.bytes = p.bytes ∧ p.index ≤ q.index)
    (fun q : Parser => q.bytes = p.bytes ∧ p.index ≤ q.index) _ ⟨rfl, le_refl _⟩ ?_) (fun q h => h.elim id id)
  intro k s h
  split
  · exact W.pure h
  · exact W.pure ⟨h.1, by have := h.2; dsimp only; omega⟩

theorem peek_ok (p : Parser) : (Parser.peek (α := α) p).2.bytes = p.bytes ∧ p.index ≤ (Parser.peek (α := α) p).2.index :=
  skip_ok (α := α) p

/-- A reader that answered has kept the text and passed at least one byte of it. -/
def Forward {β : Type} (p : Parser) (r : Option β × Parser) : Prop :=
  ∀ v, r.1 = some v → r.2.bytes = p.bytes ∧ p.index < r.2.index

theorem Forward.none {β : Type} {p q : Parser} : Forward (β := β) p (Option.none, q) := fun _ h => by cases h

theorem eat_ok (p : Parser) (c : Int) : Forward p (Parser.eat (α := α) p c) := by
  unfold Parser.eat
  have h := peek_ok (α := α) p
  change W _ (Forward p)
  dsimp only
  split
  · split
    · exact W.pure fun v _ => ⟨h.1, by have := h.2; dsimp only; omega⟩
    · exact W.pure Forward.none
  · exact W.pure Forward.none

theorem literal_ok (p : Parser) (text : Array Int) (value : Value α) (ne : 0 < text.size) :
    Forward p (Parser.literal p text value) ∧ ∀ v, (Parser.literal p text value).1 = some v → v = value := by
  unfold Parser.literal
  have h := skip_ok (α := α) p
  change W _ (fun r => Forward p r ∧ ∀ v, r.1 = some v → v = value)
  dsimp only
  split
  · split
    · exact W.pure ⟨fun v _ => ⟨h.1, by have := h.2; dsimp only [Int.ofNat_eq_natCast]; omega⟩, fun v e => by cases e; rfl⟩
    · exact W.pure ⟨Forward.none, fun v e => by cases e⟩
  · exact W.pure ⟨Forward.none, fun v e => by cases e⟩

theorem digits_ok (init : Parser) : W (forIn [0:Rs.loopFuel] init fun _ (s : Parser) =>
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO s.bytes s.index)).getD false) = true) then
        (Pure.pure (ForInStep.done s) : Id _)
      else Pure.pure (ForInStep.yield { bytes := s.bytes, index := s.index + 1 }))
    (fun s => s.bytes = init.bytes ∧ init.index ≤ s.index) := by
  refine W.bind (k := Pure.pure) _ (W.loop Rs.loopFuel _ (fun q : Parser => q.bytes = init.bytes ∧ init.index ≤ q.index)
    (fun q : Parser => q.bytes = init.bytes ∧ init.index ≤ q.index) _ ⟨rfl, le_refl _⟩ ?_) (fun q h => h.elim id id)
  intro k s h
  split
  · exact W.pure h
  · exact W.pure ⟨h.1, by have := h.2; dsimp only; omega⟩

/-- **A number is the text it was read from**: finite, and the value of exactly the bytes passed after white space. -/
def NumberRead (p : Parser) (r : Option (Value α) × Parser) : Prop :=
  ∀ v, r.1 = some v → r.2.bytes = p.bytes ∧ p.index < r.2.index ∧ ∃ x t, v = Value.Number x ∧ Num.isFinite x = true ∧
    Rs.fromUtf8 (Rs.slice p.bytes (Parser.skip (α := α) p).index r.2.index) = .ok t ∧ (Rs.parseF t : Except Unit α) = .ok x

theorem number_text {p q : Parser} {t : Array Int} {s : String} {x : α} (qb : q.bytes = p.bytes)
    (ht : (if (Parser.skip (α := α) p).index ≤ q.index ∧ q.index ≤ Int.ofNat q.bytes.size then
        some (Rs.slice q.bytes (Parser.skip (α := α) p).index q.index) else none) = some t)
    (hs : (Rs.fromUtf8 t).toOption = some s) (hx : (Rs.parseF s : Except Unit α).toOption = some x)
    (fin : Num.isFinite x = true) (lt : (Parser.skip (α := α) p).index < q.index) :
    NumberRead p (some (Value.Number x), q) := by
  intro v e
  cases e
  have h := skip_ok (α := α) p
  refine ⟨qb, by have := h.2; dsimp only; omega, x, s, rfl, fin, ?_, ?_⟩
  · split at ht
    · cases ht
      rw [← qb]
      cases f : Rs.fromUtf8 (Rs.slice q.bytes (Parser.skip (α := α) p).index q.index) with
      | error a => rw [f] at hs; cases hs
      | ok a => rw [f] at hs; cases hs; rfl
    · cases ht
  · cases f : (Rs.parseF s : Except Unit α) with
    | error a => rw [f] at hx; cases hx
    | ok a => rw [f] at hx; cases hx; rfl

theorem no_number {p q : Parser} : NumberRead (α := α) p (none, q) := fun v e => by cases e

local macro "leaf " a:term:max b:term:max : tactic => `(tactic| (
  split
  · rename_i t ht
    split
    · rename_i s hs
      split
      · rename_i x hx
        split
        · rename_i fin
          exact W.pure (number_text $a ht hs hx fin $b)
        · exact W.pure no_number
      · exact W.pure no_number
    · exact W.pure no_number
  · exact W.pure no_number))

theorem number_ok (p : Parser) : NumberRead (α := α) p (Parser.number p) := by
  unfold Parser.number
  have h := skip_ok (α := α) p
  change W _ (NumberRead p)
  dsimp only
  refine W.ite (fun _ => ?_) (fun _ => ?_)
  all_goals
    refine W.bind _ (digits_ok _) (fun s1 h1 => ?_)
    try dsimp only at h1
    refine W.ite (fun _ => W.pure no_number) (fun _ => ?_)
    refine W.ite (fun _ => ?_) (fun _ => ?_)
    · refine W.bind _ (digits_ok _) (fun s2 h2 => ?_)
      dsimp only at h2
      refine W.ite (fun _ => W.pure no_number) (fun _ => ?_)
      refine W.ite (fun _ => ?_) (fun _ => ?_)
      · refine W.ite (fun _ => ?_) (fun _ => ?_)
        all_goals
          refine W.bind _ (digits_ok _) (fun s3 h3 => ?_)
          dsimp only at h3
          refine W.ite (fun _ => W.pure no_number) (fun _ => ?_)
          leaf (by simp only [h3, h2, h1, h]) (by omega)
      · leaf (by simp only [h2, h1, h]) (by omega)
    · refine W.ite (fun _ => ?_) (fun _ => ?_)
      · refine W.ite (fun _ => ?_) (fun _ => ?_)
        all_goals
          refine W.bind _ (digits_ok _) (fun s3 h3 => ?_)
          dsimp only at h3
          refine W.ite (fun _ => W.pure no_number) (fun _ => ?_)
          leaf (by simp only [h3, h1, h]) (by omega)
      · leaf (by simp only [h1, h]) (by omega)

/-! ## Text -/

theorem string_ok (p : Parser) : Forward p (Parser.string (α := α) p) := by
  unfold Parser.string
  have h := eat_ok (α := α) p 34
  change W _ (Forward p)
  dsimp only
  split
  swap
  · exact W.pure Forward.none
  rename_i u hu
  replace h := h u hu
  refine W.bind _ (W.loop Rs.loopFuel _
    (fun s : Option (Option String × Parser) × Parser × String => s.1 = none ∧ s.2.1.bytes = p.bytes ∧ p.index < s.2.1.index)
    (fun s => ∃ r, s.1 = some r ∧ Forward p r) _ ⟨rfl, h.1, h.2⟩ ?_) ?_
  · intro k s ⟨a, b, c⟩
    split
    swap
    · exact W.pure ⟨_, rfl, Forward.none⟩
    split
    · exact W.pure ⟨_, rfl, fun v _ => ⟨b, by dsimp only; omega⟩⟩
    · split
      swap
      · exact W.pure ⟨_, rfl, Forward.none⟩
      split
      all_goals try first
        | exact W.pure ⟨rfl, b, by dsimp only; omega⟩
        | exact W.pure ⟨_, rfl, Forward.none⟩
      split
      swap
      · exact W.pure ⟨_, rfl, Forward.none⟩
      split
      swap
      · exact W.pure ⟨_, rfl, Forward.none⟩
      split
      swap
      · exact W.pure ⟨_, rfl, Forward.none⟩
      split
      swap
      · exact W.pure ⟨_, rfl, Forward.none⟩
      exact W.pure ⟨rfl, b, by dsimp only; omega⟩
    · refine W.ite (fun _ => W.pure ⟨rfl, b, by dsimp only; omega⟩) (fun _ => ?_)
      split
      swap
      · exact W.pure ⟨_, rfl, Forward.none⟩
      split
      swap
      · exact W.pure ⟨_, rfl, Forward.none⟩
      split
      swap
      · exact W.pure ⟨_, rfl, Forward.none⟩
      refine W.ite (fun _ => W.pure ⟨_, rfl, Forward.none⟩) (fun _ => ?_)
      exact W.pure ⟨rfl, b, by dsimp only [Int.ofNat_eq_natCast]; omega⟩
  · rintro ⟨a, b⟩ (⟨h, _⟩ | ⟨r, h, f⟩)
    · cases h; exact W.pure fun v e => by cases e
    · cases h; exact W.pure f

/-! ## Values -/

/-- A value whose lists and objects, met at depth `d`, are nowhere deeper than 64. -/
inductive Within : Int → Value α → Prop
  | null (d) : Within d .Null
  | bool (d b) : Within d (.Bool b)
  | number (d x) : Within d (.Number x)
  | string (d s) : Within d (.String s)
  | array (d items) (h : d ≤ 64) (all : ∀ x ∈ items, Within (d + 1) x) : Within d (.Array items)
  | object (d map) (h : d ≤ 64) (all : ∀ e ∈ map, Within (d + 1) e.2) : Within d (.Object map)

/-- What a reader of values promises when it answers. -/
def Read (p : Parser) (d : Int) (r : Option (Value α) × Parser) : Prop :=
  ∀ v, r.1 = some v → r.2.bytes = p.bytes ∧ p.index < r.2.index ∧ Within d v

theorem Read.none {p q : Parser} {d : Int} : Read (α := α) p d (Option.none, q) := fun _ h => by cases h

theorem array_once (rec' : Unit → Parser.array.Cycle α) (p : Parser) (d : Int) (hd : d ≤ 64)
    (H : ∀ q e, Read q e ((rec' ()).projections_models_json_Parser_value q e)) :
    Read p d (Parser.array.once rec' p d) := by
  unfold Parser.array.once
  generalize Rs.loopFuel = fuel
  rcases hr : rec' () with ⟨fa, fo, fv⟩
  simp only [hr] at H ⊢
  have h := eat_ok (α := α) p 91
  change W _ (Read p d)
  try dsimp only
  generalize Parser.eat (α := α) p 91 = r0 at h ⊢
  split
  swap
  · exact W.pure Read.none
  rename_i u hu
  replace h := h u hu
  have k := peek_ok (α := α) r0.2
  generalize Parser.peek (α := α) r0.2 = r1 at k ⊢
  split
  swap
  · exact W.pure Read.none
  refine W.ite (fun _ => W.pure fun v e => ?_) (fun _ => ?_)
  · cases e
    exact ⟨k.1.trans h.1, by dsimp only; omega, .array _ _ hd (fun x hx => by simp at hx)⟩
  refine W.bind _ (W.loop fuel _
    (fun s : Option (Option (Value α) × Parser) × Parser × Array (Value α) =>
      s.1 = none ∧ s.2.1.bytes = p.bytes ∧ p.index < s.2.1.index ∧ ∀ x ∈ s.2.2, Within (d + 1) x)
    (fun s => ∃ r, s.1 = some r ∧ Read p d r) _ ⟨rfl, k.1.trans h.1, by dsimp only; omega, fun x hx => by simp at hx⟩ ?_) ?_
  · intro k s ⟨a, b, c, all⟩
    split
    swap
    · exact W.pure ⟨_, rfl, Read.none⟩
    rename_i v hv
    obtain ⟨v1, v2, v3⟩ := H _ _ v hv
    have q := peek_ok (α := α) (fv s.2.1 (d + 1)).2
    have all' : ∀ x ∈ s.2.2.push v, Within (d + 1) x := by
      intro x hx
      rcases Array.mem_push.1 hx with hx | rfl
      · exact all x hx
      · exact v3
    split
    swap
    · exact W.pure ⟨_, rfl, Read.none⟩
    split
    · exact W.pure ⟨rfl, q.1.trans (v1.trans b), Int.lt_add_one_of_le ((le_of_lt c).trans ((le_of_lt v2).trans q.2)), all'⟩
    · refine W.pure ⟨_, rfl, fun w e => ?_⟩
      cases e
      exact ⟨q.1.trans (v1.trans b), Int.lt_add_one_of_le ((le_of_lt c).trans ((le_of_lt v2).trans q.2)), .array _ _ hd all'⟩
    · exact W.pure ⟨_, rfl, Read.none⟩
  · rintro ⟨a, b⟩ (⟨h, _⟩ | ⟨r, h, f⟩)
    · cases h; exact W.pure fun v e => by cases e
    · cases h; exact W.pure f

theorem mem_mapPut {m : Array (String × Value α)} {k : String} {v : Value α} {P : Value α → Prop}
    (h : ∀ e ∈ m, P e.2) (hv : P v) : ∀ e ∈ Rs.mapPut (some Rs.cmpS) m k v, P e.2 := by
  unfold Rs.mapPut
  split
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Array.mem_map.1 he
    split
    · exact hv
    · exact h a ha
  · dsimp only
    unfold Rs.insertAt
    intro e he
    rw [Array.mem_append, Array.mem_append] at he
    rcases he with (he | he) | he
    · exact h e (by
        have := Array.mem_toList_iff.2 he
        rw [Array.toList_takeWhile] at this
        exact Array.mem_toList_iff.1 ((List.takeWhile_sublist _).subset this))
    · simp at he; subst he; exact hv
    · have := Array.mem_toList_iff.2 he
      rw [Array.toList_extract] at this
      exact h e (Array.mem_toList_iff.1 (List.mem_of_mem_drop (List.mem_of_mem_take (by simpa [List.extract] using this))))

theorem object_once (rec' : Unit → Parser.array.Cycle α) (p : Parser) (d : Int) (hd : d ≤ 64)
    (H : ∀ q e, Read q e ((rec' ()).projections_models_json_Parser_value q e)) :
    Read p d (Parser.object.once rec' p d) := by
  unfold Parser.object.once
  generalize Rs.loopFuel = fuel
  rcases hr : rec' () with ⟨fa, fo, fv⟩
  simp only [hr] at H ⊢
  have h := eat_ok (α := α) p 123
  change W _ (Read p d)
  try dsimp only
  generalize Parser.eat (α := α) p 123 = r0 at h ⊢
  split
  swap
  · exact W.pure Read.none
  rename_i u hu
  replace h := h u hu
  have k := peek_ok (α := α) r0.2
  generalize Parser.peek (α := α) r0.2 = r1 at k ⊢
  split
  swap
  · exact W.pure Read.none
  refine W.ite (fun _ => W.pure fun v e => ?_) (fun _ => ?_)
  · cases e
    exact ⟨k.1.trans h.1, by dsimp only; omega, .object _ _ hd (fun x hx => by simp at hx)⟩
  refine W.bind _ (W.loop fuel _
    (fun s : Option (Option (Value α) × Parser) × Parser × Array (String × Value α) =>
      s.1 = none ∧ s.2.1.bytes = p.bytes ∧ p.index < s.2.1.index ∧ ∀ x ∈ s.2.2, Within (d + 1) x.2)
    (fun s => ∃ r, s.1 = some r ∧ Read p d r) _ ⟨rfl, k.1.trans h.1, by dsimp only; omega, fun x hx => by simp at hx⟩ ?_) ?_
  · intro k s ⟨a, b, c, all⟩
    split
    swap
    · exact W.pure ⟨_, rfl, Read.none⟩
    rename_i key hkey
    obtain ⟨t1, t2⟩ := string_ok (α := α) _ key hkey
    generalize Parser.string (α := α) s.2.1 = r2 at *
    split
    swap
    · exact W.pure ⟨_, rfl, Read.none⟩
    rename_i u2 hu2
    obtain ⟨w1, w2⟩ := eat_ok (α := α) _ 58 u2 hu2
    generalize Parser.eat (α := α) r2.2 58 = r3 at *
    split
    swap
    · exact W.pure ⟨_, rfl, Read.none⟩
    rename_i v hv
    obtain ⟨v1, v2, v3⟩ := H _ _ v hv
    have q := peek_ok (α := α) (fv r3.2 (d + 1)).2
    have all' := mem_mapPut (k := key) (P := Within (d + 1)) all v3
    split
    swap
    · exact W.pure ⟨_, rfl, Read.none⟩
    split
    · exact W.pure ⟨rfl, q.1.trans (v1.trans (w1.trans (t1.trans b))), Int.lt_add_one_of_le ((le_of_lt c).trans ((le_of_lt t2).trans ((le_of_lt w2).trans ((le_of_lt v2).trans q.2)))), all'⟩
    · refine W.pure ⟨_, rfl, fun w e => ?_⟩
      cases e
      exact ⟨q.1.trans (v1.trans (w1.trans (t1.trans b))), Int.lt_add_one_of_le ((le_of_lt c).trans ((le_of_lt t2).trans ((le_of_lt w2).trans ((le_of_lt v2).trans q.2)))), .object _ _ hd all'⟩
    · exact W.pure ⟨_, rfl, Read.none⟩
  · rintro ⟨a, b⟩ (⟨h, _⟩ | ⟨r, h, f⟩)
    · cases h; exact W.pure fun v e => by cases e
    · cases h; exact W.pure f

theorem value_once (rec' : Unit → Parser.array.Cycle α) (p : Parser) (d : Int)
    (A : ∀ q e, e ≤ 64 → Read q e ((rec' ()).projections_models_json_Parser_array q e))
    (O : ∀ q e, e ≤ 64 → Read q e ((rec' ()).projections_models_json_Parser_object q e)) :
    Read p d (Parser.value.once rec' p d) := by
  unfold Parser.value.once
  have h := peek_ok (α := α) p
  change W _ (Read p d)
  dsimp only
  refine W.ite (fun _ => W.pure Read.none) (fun hd => ?_)
  have hd : d ≤ 64 := by unfold MAX_DEPTH at hd; omega
  have up : ∀ r : Option (Value α) × Parser, Read (Parser.peek (α := α) p).2 d r → Read p d r := by
    intro r f v e
    obtain ⟨a, b, c⟩ := f v e
    exact ⟨a.trans h.1, by omega, c⟩
  have lit : ∀ text (value : Value α), 0 < text.size → Within d value →
      Read (Parser.peek (α := α) p).2 d (Parser.literal (Parser.peek (α := α) p).2 text value) := by
    intro text value ne w v e
    obtain ⟨a, b⟩ := literal_ok (α := α) (Parser.peek (α := α) p).2 text value ne
    obtain ⟨a1, a2⟩ := a v e
    exact ⟨a1, a2, by rw [b v e]; exact w⟩
  split
  swap
  · exact W.pure Read.none
  split
  · exact W.pure (up _ (lit _ _ (by simp) (.null d)))
  · exact W.pure (up _ (lit _ _ (by simp) (.bool d _)))
  · exact W.pure (up _ (lit _ _ (by simp) (.bool d _)))
  · refine W.pure (up _ fun v e => ?_)
    cases hs : (Parser.string (α := α) (Parser.peek (α := α) p).2).1 with
    | none => rw [hs] at e; cases e
    | some s =>
      rw [hs] at e; cases e
      obtain ⟨a, b⟩ := string_ok (α := α) _ s hs
      exact ⟨a, b, .string d s⟩
  · exact W.pure (up _ (A _ _ hd))
  · exact W.pure (up _ (O _ _ hd))
  · refine W.ite (fun _ => W.pure (up _ fun v e => ?_)) (fun _ => W.pure Read.none)
    obtain ⟨a, b, x, t, rfl, _⟩ := number_ok (α := α) _ v e
    exact ⟨a, b, .number d x⟩

theorem deep_ok (n : Nat) : (∀ (q : Parser) e, e ≤ 64 → Read q e ((Parser.array.deep (α := α) n ()).projections_models_json_Parser_array q e)) ∧
    (∀ (q : Parser) e, e ≤ 64 → Read q e ((Parser.array.deep (α := α) n ()).projections_models_json_Parser_object q e)) ∧
    ∀ (q : Parser) e, Read q e ((Parser.array.deep (α := α) n ()).projections_models_json_Parser_value q e) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | succ n ih =>
    exact ⟨fun q e he => array_once _ q e he ih.2.2, fun q e he => object_once _ q e he ih.2.2,
      fun q e => value_once _ q e ih.1 ih.2.1⟩

/-- **A value read moves the reader forward, keeps the text and nests no deeper than 64.** -/
theorem value_ok (p : Parser) (d : Int) : Read (α := α) p d (Parser.value p d) :=
  value_once _ p d (deep_ok _).1 (deep_ok _).2.1

/-- **What follows the document is refused**: when `parse` answers, the value was read from the start of the text (after
the three bytes of a byte order mark, if any), and only white space is left behind it. -/
theorem parse_ok (text : String) (v : Value α) (h : parse text = some v) : ∃ start q : Parser,
    start.bytes = Rs.bytes text ∧ (start.index = 0 ∨ (start.index = 3 ∧
      [239, 187, 191] <+: (Rs.bytes text).toList)) ∧
    Parser.value start 0 = (some v, q) ∧ q.bytes = Rs.bytes text ∧ start.index < q.index ∧ Within 0 v ∧
    (Parser.skip (α := α) q).index = (Rs.bytes text).size := by
  unfold parse at h
  dsimp only at h
  have main : ∀ start : Parser, start.bytes = Rs.bytes text →
      (match (Parser.value (α := α) start 0).1 with
        | some t'3 => if (Parser.skip (α := α) (Parser.value (α := α) start 0).2).index ≠
            Int.ofNat (Parser.skip (α := α) (Parser.value (α := α) start 0).2).bytes.size then none else some t'3
        | _ => none) = some v → ∃ q, Parser.value start 0 = (some v, q) ∧ q.bytes = Rs.bytes text ∧ start.index < q.index ∧
          Within 0 v ∧ (Parser.skip (α := α) q).index = (Rs.bytes text).size := by
    intro start hb h
    split at h
    · rename_i w hw
      split at h
      · cases h
      · rename_i c
        cases h
        obtain ⟨a, b, d⟩ := value_ok start 0 _ hw
        refine ⟨(Parser.value (α := α) start 0).2, Prod.ext hw rfl, a.trans hb, b, d, ?_⟩
        rw [not_not.1 c, (skip_ok (α := α) _).1, a, hb]; rfl
    · cases h
  split at h
  · rename_i bom
    obtain ⟨q, hq⟩ := main _ rfl h
    exact ⟨_, q, rfl, Or.inr ⟨rfl, List.isPrefixOf_iff_prefix.1 bom⟩, hq⟩
  · obtain ⟨q, hq⟩ := main _ rfl h
    exact ⟨_, q, rfl, Or.inl rfl, hq⟩

end ProjModel.Gen.projections.models.json.GrJson
