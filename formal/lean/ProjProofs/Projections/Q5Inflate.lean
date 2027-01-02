import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.inflate

/-! # `inflate`: the two tables of a block, the blocks one after the other -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.models.inflate.Q5

open ProjModel ProjModel.Gen.projections.models.inflate LotC

variable {α : Type} [Num α]

/-! ## Loops of a function that can stop early -/

/-- What holds of the answer. -/
def q5_P {β : Type} (Q : β → Prop) (x : Id β) : Prop := Q (Id.run x)

theorem q5_P_pure {β : Type} {Q : β → Prop} {b : β} (h : Q b) : q5_P Q (pure b) := h

theorem q5_P_bind {β γ : Type} {Q : γ → Prop} {x : Id β} {k : β → Id γ} (R : β → Prop) (hx : q5_P R x)
    (hk : ∀ b, R b → q5_P Q (k b)) : q5_P Q (x >>= k) := hk _ hx

/-- The state after a round, whether the loop goes on or stops. -/
def q5_state {σ : Type} : ForInStep σ → σ
  | .done s => s
  | .yield s => s

/-- One property of the state, true at the start and after each round, whether the loop goes on or stops. -/
theorem q5_id_loop {ι σ : Type} (I : σ → Prop) (l : List ι) (init : σ) (f : ι → σ → Id (ForInStep σ)) (h0 : I init)
    (step : ∀ a s, I s → q5_P (fun r => I (q5_state r)) (f a s)) : q5_P I (forIn l init f) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih =>
    rw [List.forIn_cons]
    refine q5_P_bind _ (step a init h0) fun r hr => ?_
    cases r with
    | done s' => exact hr
    | yield s' => exact ih s' hr

theorem q5_id_array {ι σ : Type} (I : σ → Prop) (l : Array ι) (init : σ) (f : ι → σ → Id (ForInStep σ)) (h0 : I init)
    (step : ∀ a s, I s → q5_P (fun r => I (q5_state r)) (f a s)) : q5_P I (forIn l init f) := by
  rw [← Array.forIn_toList]; exact q5_id_loop I _ init f h0 step

theorem q5_id_while {σ : Type} (I : σ → Prop) (n : ℕ) (init : σ) (f : ℕ → σ → Id (ForInStep σ)) (h0 : I init)
    (step : ∀ a s, I s → q5_P (fun r => I (q5_state r)) (f a s)) : q5_P I (forIn [0:n] init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact q5_id_loop I _ init f h0 step

/-! ## The tables of a block -/

theorem q5_getO_mem {a : Array Int} {i v : Int} (h : Rs.getO a i = some v) : v ∈ a := Array.mem_of_getElem? h

theorem q5_set_mem {a : Array Int} {i v : Int} (P : Int → Prop) (h : ∀ x ∈ a, P x) (hv : P v) : ∀ x ∈ Rs.setIdx a i v, P x := by
  intro x hx
  rcases Array.mem_or_eq_of_mem_setIfInBounds hx with m | rfl
  · exact h x m
  · exact hv

theorem q5_idx_mem {a : Array Int} {i : Int} (P : Int → Prop) (h : ∀ x ∈ a, P x) (h0 : P 0) : P (Rs.idx a i) := by
  unfold Rs.idx Array.getD
  split
  · exact h _ (Array.getElem_mem _)
  · exact h0

/-- A function that gave up early gave nothing. -/
def q5_early {β γ : Type} (o : Option (Option β × γ)) : Prop := ∀ v, o = some v → v.1 = none

theorem q5_early_none {β γ : Type} : q5_early (none : Option (Option β × γ)) := fun _ h => by cases h

theorem q5_early_some {β γ : Type} {g : γ} : q5_early (some ((none : Option β), g)) := fun _ h => by cases h; rfl

theorem q5_pull_nonneg (s : Bits) (n : Int) : ∀ v, (Bits.pull (α := α) s n).1 = some v → 0 ≤ v := by
  change q5_P (fun r : Option Int × Bits => ∀ v, r.1 = some v → 0 ≤ v) _
  refine q5_P_bind (fun s : Option (Option ℤ × Bits) × Bits => q5_early s.1) (q5_id_while _ _ _ _ q5_early_none ?_) ?_
  · rintro a ⟨o, q⟩ h
    dsimp only
    split
    · exact q5_early_none
    · split
      · exact q5_early_none
      · exact q5_early_some
  · rintro ⟨o, q⟩ h v
    dsimp only at h ⊢
    cases o with
    | some q => intro e; change q.1 = some v at e; rw [h q rfl] at e; cases e
    | none => intro e; cases e; exact Int.natCast_nonneg _

theorem q5_checked {c : Prop} [Decidable c] {x n : Int} (h : (if c then Except.ok x else Except.error ()).toOption = some n) :
    c ∧ n = x := by
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

/-- **The tables of a block of type 2** are made of what the format allows and of nothing else: from 257 to 286 lengths for the
bytes and lengths of copies, from 1 to 30 for the distances, each length between 0 and 15. -/
theorem q5_dynamic_pair (bits : Bits) (lit dist : Huff) (h : (dynamic_pair (α := α) bits).1 = some (lit, dist)) :
    ∃ a b : Array Int, construct (α := α) a = some lit ∧ construct (α := α) b = some dist ∧
      257 ≤ a.size ∧ a.size ≤ 286 ∧ 1 ≤ b.size ∧ b.size ≤ 30 ∧ (∀ x ∈ a, 0 ≤ x ∧ x ≤ 15) ∧ ∀ x ∈ b, 0 ≤ x ∧ x ≤ 15 := by
  revert lit dist
  let Q : Option (Huff × Huff) × Bits → Prop := fun r => ∀ lit dist, r.1 = some (lit, dist) →
    ∃ a b : Array Int, construct (α := α) a = some lit ∧ construct (α := α) b = some dist ∧
      257 ≤ a.size ∧ a.size ≤ 286 ∧ 1 ≤ b.size ∧ b.size ≤ 30 ∧ (∀ x ∈ a, 0 ≤ x ∧ x ≤ 15) ∧ ∀ x ∈ b, 0 ≤ x ∧ x ≤ 15
  have no : ∀ q : Bits, Q (none, q) := fun q _ _ h => by cases h
  change q5_P Q (dynamic_pair (α := α) bits)
  unfold dynamic_pair
  dsimp only
  split
  swap
  · exact no _
  rename_i v1 h1
  split
  swap
  · exact no _
  rename_i n1 e1
  split
  swap
  · exact no _
  rename_i v2 h2
  split
  swap
  · exact no _
  rename_i n2 e2
  split
  swap
  · exact no _
  rename_i v3 h3
  split
  swap
  · exact no _
  rename_i n3 e3
  split
  · exact no _
  rename_i small
  refine q5_P_bind (fun s : Option (Option (Huff × Huff) × Bits) × Bits × Array Int => q5_early s.1) (q5_id_array _ _ _ _ q5_early_none ?_) ?_
  · rintro a ⟨o, q, l⟩ h
    dsimp only
    split
    · split
      · exact q5_early_none
      · exact q5_early_some
    · exact q5_early_some
  rintro ⟨o, q, cl⟩ h
  dsimp only at h ⊢
  cases o with
  | some r =>
    obtain ⟨v, g⟩ := r
    obtain rfl : v = none := h _ rfl
    exact no _
  | none =>
  dsimp only
  split
  swap
  · exact no _
  rename_i coder _
  let I : Option (Option (Huff × Huff) × Bits) × Array Int × Int → Prop := fun s =>
    q5_early s.1 ∧ s.2.1.size = (n1 + n2).toNat ∧ ∀ x ∈ s.2.1, 0 ≤ x ∧ x ≤ 15
  have give : ∀ l k (q : Bits), I (none, l, k) → I (some (none, q), l, k) := fun l k q h => ⟨q5_early_some, h.2⟩
  have set : ∀ l k k' i v, I (none, l, k) → 0 ≤ v ∧ v ≤ 15 → I (none, Rs.setIdx l i v, k') := fun l k k' i v h hv =>
    ⟨q5_early_none, by rw [setIdx_size]; exact h.2.1, q5_set_mem (fun x => 0 ≤ x ∧ x ≤ 15) h.2.2 hv⟩
  refine q5_P_bind (fun s : Option (Option (Huff × Huff) × Bits) × Bits × Array Int × Int => I (s.1, s.2.2))
    (q5_id_while _ _ _ _ ⟨q5_early_none, by simp, fun x hx => ?_⟩ ?_) ?_
  · obtain ⟨_, rfl⟩ := Array.mem_replicate.mp hx; norm_num
  · rintro a ⟨o, q, l, k⟩ hI
    have hI : I (none, l, k) := ⟨q5_early_none, hI.2⟩
    dsimp only
    repeat first
      | exact hI
      | exact give _ _ _ hI
      | exact set _ _ _ _ _ hI ‹_›
      | refine q5_P_bind I (q5_id_array I _ _ _ hI ?_) ?_
      | split
    · rintro _ ⟨o, l', k'⟩ hs
      have hs : I (none, l', k') := ⟨q5_early_none, hs.2⟩
      dsimp only
      split
      · exact set _ _ _ _ _ hs (q5_idx_mem (fun x => 0 ≤ x ∧ x ≤ 15) hI.2.2 (by norm_num))
      · exact give _ _ _ hs
    · rintro ⟨o, l', k'⟩ hs
      dsimp only
      split
      · exact hs
      · exact ⟨q5_early_none, hs.2⟩
    all_goals repeat first
      | exact ⟨q5_early_none, hI.2⟩
      | exact ⟨q5_early_some, hI.2⟩
      | split
  rintro ⟨o, q, l, k⟩ hI
  dsimp only at hI ⊢
  cases o with
  | some r =>
    obtain ⟨v, g⟩ := r
    obtain rfl : v = none := hI.1 _ rfl
    exact no _
  | none =>
  dsimp only
  split
  · exact no _
  split
  swap
  · exact no _
  rename_i a ha
  split
  swap
  · exact no _
  rename_i b hb
  intro x y e
  cases e
  have p1 := q5_pull_nonneg (α := α) _ _ _ h1
  have p2 := q5_pull_nonneg (α := α) _ _ _ h2
  have m1 := q5_checked e1
  have m2 := q5_checked e2
  obtain ⟨-, size, all⟩ := hI
  simp only at size all
  have cut : ∀ lo hi : Int, ∀ x ∈ Rs.slice l lo hi, 0 ≤ x ∧ x ≤ 15 := fun lo hi x m => by
    obtain ⟨i, _, e⟩ := Array.mem_extract_iff_getElem.mp m
    exact e ▸ all _ (Array.getElem_mem _)
  refine ⟨_, _, ha, hb, ?_, ?_, ?_, ?_, cut _ _, cut _ _⟩ <;>
  · simp only [Rs.slice, Array.size_extract, Int.ofNat_eq_natCast]
    omega

/-! ## The blocks -/

/-- Every number is a byte. -/
def q5_bytes (a : Array Int) : Prop := ∀ b ∈ a, 0 ≤ b ∧ b < 256

theorem q5_bytes_push {a : Array Int} {b : Int} (h : q5_bytes a) (hb : 0 ≤ b ∧ b < 256) : q5_bytes (a.push b) := by
  intro x hx
  rcases Array.mem_push.mp hx with m | rfl
  · exact h x m
  · exact hb

/-- A block of codes adds bytes only. -/
theorem q5_codes_bytes (bits : Bits) (lit dist : Huff) (out : Array Int) (h : q5_bytes out) :
    q5_bytes (inflate_codes (α := α) bits lit dist out).2.2 := by
  let J : Option (Option Unit × Bits × Array Int) × Bits × Array Int → Prop := fun s =>
    (∀ r, s.1 = some r → q5_bytes r.2.2) ∧ q5_bytes s.2.2
  have some' : ∀ (r : Option Unit) (q q' : Bits) o, q5_bytes o → J (some (r, q, o), q', o) := fun r q q' o h => ⟨fun _ e => by cases e; exact h, h⟩
  have none' : ∀ (q : Bits) o, q5_bytes o → J (none, q, o) := fun q o h => ⟨fun _ e => absurd e (by simp), h⟩
  change q5_P (fun r : Option Unit × Bits × Array Int => q5_bytes r.2.2) (inflate_codes (α := α) bits lit dist out)
  unfold inflate_codes
  refine q5_P_bind J (q5_id_while J _ _ _ (none' _ _ h) ?_) ?_
  · rintro a ⟨o, q, l⟩ ⟨-, hs⟩
    dsimp only at hs ⊢
    repeat first
      | exact none' _ _ hs
      | exact some' _ _ _ _ hs
      | exact none' _ _ (q5_bytes_push hs (by have := (q5_checked ‹_›); omega))
      | exact some' _ _ _ _ (q5_bytes_push hs (by have := (q5_checked ‹_›); omega))
      | refine q5_P_bind (fun s : Option (Option Unit × Bits × Array Int) × Array Int => J (s.1, q, s.2)) (q5_id_array _ _ _ _ (none' _ _ hs) ?_) ?_
      | split
    · rintro _ ⟨o, l⟩ ⟨-, hs⟩
      dsimp only at hs ⊢
      split
      · have hb := hs _ (Array.mem_of_getElem? ‹_›)
        split
        · exact some' _ _ q _ (q5_bytes_push hs hb)
        · exact none' q _ (q5_bytes_push hs hb)
      · exact some' _ _ q _ hs
    · rintro ⟨o, l⟩ hs
      dsimp only
      split
      · exact ⟨fun r e => hs.1 r e, hs.2⟩
      · split
        · exact some' _ _ _ _ hs.2
        · exact none' _ _ hs.2
    all_goals repeat first
      | exact none' _ _ hs
      | exact some' _ _ _ _ hs
      | split
  · rintro ⟨o, q, l⟩ hs
    dsimp only
    cases o with
    | some r => exact hs.1 _ rfl
    | none => intro b hb; exact absurd hb (Array.not_mem_empty b)

/-- What holds of the answer, when there is one. -/
def q5_S {β : Type} (Q : β → Prop) (x : Option β) : Prop := ∀ r, x = some r → Q r

theorem q5_S_bind {β γ : Type} {Q : γ → Prop} {x : Option β} {k : β → Option γ} (R : β → Prop) (hx : q5_S R x)
    (hk : ∀ b, x = some b → R b → q5_S Q (k b)) : q5_S Q (x >>= k) := fun r e => by
  cases x with
  | none => cases e
  | some b => exact hk b rfl (hx b rfl) r e

theorem q5_S_no {β : Type} {Q : β → Prop} : q5_S Q none := fun _ h => by cases h

theorem q5_S_no_bind {β γ : Type} {Q : γ → Prop} {k : β → Option γ} : q5_S Q ((none : Option β) >>= k) := fun _ h => by cases h

theorem q5_S_some {β : Type} {Q : β → Prop} {b : β} (h : Q b) : q5_S Q (some b) := fun _ e => by cases e; exact h

theorem q5_S_while {σ : Type} (I : σ → Prop) (n : ℕ) (init : σ) (f : ℕ → σ → Option (ForInStep σ)) (h0 : I init)
    (step : ∀ a s, I s → q5_S (fun r => I (q5_state r)) (f a s)) : q5_S I (forIn [0:n] init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = l
  induction l generalizing init with
  | nil => exact q5_S_some h0
  | cons a l ih =>
    rw [List.forIn_cons]
    refine q5_S_bind _ (step a init h0) fun r _ hr => ?_
    cases r with
    | done s' => exact q5_S_some hr
    | yield s' => exact ih s' hr

/-- **What is decompressed is bytes**: from a stream of bytes, every number of the answer is between 0 and 255. -/
theorem q5_inflate_bytes (data out : Array Int) (used : Int) (hd : ∀ b ∈ data, 0 ≤ b ∧ b < 256)
    (h : inflate_blocks (α := α) data = some (out, used)) : ∀ b ∈ out, 0 ≤ b ∧ b < 256 := by
  suffices k : q5_S (fun r => q5_bytes r.1) (inflate_blocks (α := α) data) from k _ h
  unfold inflate_blocks
  dsimp only
  refine q5_S_bind (fun _ => True) (fun _ _ => trivial) fun p _ _ => ?_
  let I : Option (Array Int × Int) × Bits × Array Int → Prop := fun s => (∀ r, s.1 = some r → q5_bytes r.1) ∧ q5_bytes s.2.2
  have go : ∀ (q : Bits) o, q5_bytes o → I (none, q, o) := fun q o h => ⟨fun _ e => absurd e (by simp), h⟩
  have fin : ∀ (q : Bits) o n w, some (o, n) = some w → q5_bytes o → I (some w, q, o) := fun q o n w e h =>
    ⟨fun r e' => by cases e; cases e'; exact h, h⟩
  have more : ∀ (o piece : Array Int) lo hi, some (Rs.slice data lo hi) = some piece → q5_bytes o → q5_bytes (o ++ piece) := by
    intro o piece lo hi e h b hb
    cases e
    rcases Array.mem_append.mp hb with m | m
    · exact h b m
    · obtain ⟨i, _, e⟩ := Array.mem_extract_iff_getElem.mp m
      exact e ▸ hd _ (Array.getElem_mem _)
  refine q5_S_bind I (q5_S_while I _ _ _ (go _ _ (fun b hb => absurd hb (Array.not_mem_empty b))) ?_) ?_
  swap
  · rintro ⟨o, q, l⟩ _ hs
    dsimp only
    cases o with
    | some r => exact q5_S_some (hs.1 _ rfl)
    | none => exact q5_S_some fun b hb => absurd hb (Array.not_mem_empty b)
  rintro a ⟨o, q, l⟩ ⟨-, hs⟩
  dsimp only at hs ⊢
  repeat first
    | exact q5_S_no
    | exact q5_S_no_bind
    | exact q5_S_some (go _ _ hs)
    | exact q5_S_some (go _ _ (q5_codes_bytes _ _ _ _ hs))
    | exact q5_S_some (go _ _ (more _ _ _ _ ‹_› hs))
    | exact q5_S_some (fin _ _ _ _ ‹_› hs)
    | exact q5_S_some (fin _ _ _ _ ‹_› (q5_codes_bytes _ _ _ _ hs))
    | exact q5_S_some (fin _ _ _ _ ‹_› (more _ _ _ _ ‹_› hs))
    | refine q5_S_bind (fun _ => True) (fun _ _ => trivial) fun _ _ _ => ?_
    | split

end ProjModel.Gen.projections.models.inflate.Q5
