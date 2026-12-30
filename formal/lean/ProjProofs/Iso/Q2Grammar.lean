import ProjProofs.LemmasA
import ProjModel.Gen.iso19111.wkt_grammar.s02

/-! # The grammar check of WKT: its lexer and its messages -/

namespace ProjModel.Q2Grammar

open ProjModel Gen.iso19111.wkt_grammar LotA

variable {α : Type} [Num α]

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)

private theorem q2_bind {β γ : Type} {G : Prop} (P : β → Prop) {x : Id β} {f : β → Id γ} {r : γ} (h : (x >>= f) = r) (hx : P x)
    (k : ∀ s, P s → f s = r → G) : G := k x hx h

/-! ## The message of an error -/

/-- The state of the loop of `Context.error`: `(start, around, index)`. -/
private def Around (c : Context) (s : Int × Array Int × Int) : Prop :=
  0 ≤ s.1 ∧ s.1 ≤ c.last_success + 1 ∧ c.last_success - 40 ≤ s.1 ∧ s.1 ≤ s.2.2 ∧ s.2.2 ≤ c.input.size ∧ s.2.2 ≤ c.last_success + 40 ∧
    s.2.1 = Rs.slice c.input s.1 s.2.2 ∧ ∀ b ∈ s.2.1, b ≠ 10 ∧ b ≠ 13

/-- The place of the lexer is in its text. -/
def Inside (c : Context) : Prop := 0 ≤ c.last_success ∧ c.last_success ≤ c.next ∧ c.next ≤ c.input.size ∧ c.input.size ≤ 2 ^ 63

private theorem q2_slice_push (a : Array Int) (i j : Int) (h0 : 0 ≤ i) (h1 : i ≤ j) (h2 : j < a.size) :
    (Rs.slice a i j).push (Rs.idx a j) = Rs.slice a i (j + 1) := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (h0.trans h1)
  have h2 : j < a.size := by omega
  have h1 : i ≤ j := by omega
  have e : ((j : Int) + 1).toNat = j + 1 := by omega
  simp only [Rs.slice, Rs.idx, Int.toNat_natCast, e]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2]
  simp only [Option.getD_some]
  rw [Array.push_extract_getElem h2, Nat.min_eq_left h1]

/-- A message of the grammar on the text `input` for an error at the byte `n`: `Parsing error : ` and the reason; on the next
line a piece of the text, `input[start..stop]`, of at most eighty bytes and without a line break; on the last line a caret,
after as many spaces as there are bytes from `start` to `n`. -/
def Message (input : Array Int) (n : Int) (m : Array Int) : Prop :=
  ∃ (reason : String) (start stop : Int), 0 ≤ start ∧ start ≤ n + 1 ∧ start ≤ stop ∧ stop ≤ input.size ∧ stop - start ≤ 80 ∧
    (∀ b ∈ Rs.slice input start stop, b ≠ 10 ∧ b ≠ 13) ∧
    m = Rs.bytes ("Parsing error : " ++ reason ++ ". Error occurred around:\n") ++ Rs.slice input start stop ++
      #[10] ++ Array.replicate (n - start).toNat 32 ++ #[94]

/-- The message of an error shows the place of the error: a caret under it, in a piece of its line. -/
theorem q2_error (c : Context) (reason : String) (hc : Inside c) : Message c.input c.last_success (c.error (α := α) reason) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  generalize e : c.error (α := α) reason = m
  unfold Context.error at e
  extract_lets text n start0 around0 index0 at e
  have s0 : start0 = max 0 (c.last_success - 40) := by
    show max 0 (min (2 ^ 64 - 1) (c.last_success - 40)) = _
    rw [min_eq_right (by omega)]
  refine q2_bind (Around c) e ?_ ?_
  · refine or_self_iff.mp (range_inv_id _ _ (Around c) (Around c) ?_ ?_ _ ?_)
    · rintro i ⟨start, around, index⟩ s' ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ h
      dsimp only at a1 a2 a3 a4 a5 a6 a7 a8
      refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
      have k : index < c.last_success + 40 ∧ index < Int.ofNat c.input.size := not_not.mp k
      have k2 : index < c.input.size := k.2
      refine q2_ite h (fun _ h => q2_ite h (fun _ h => by cases h) (fun j h => ?_)) (fun j h => ?_)
      · cases h
        have j : ¬ index > c.last_success := j
        exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl, by dsimp only; omega, by dsimp only; omega,
          by show (#[] : Array Int) = Rs.slice c.input (index + 1) (index + 1); simp [Rs.slice],
          fun b hb => absurd (show b ∈ (#[] : Array Int) from hb) (by simp)⟩
      · cases h
        refine ⟨a1, a2, a3, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · show around.push _ = _
          rw [a7]; exact q2_slice_push _ _ _ a1 a4 k2
        · intro b hb
          rcases Array.mem_push.mp hb with hb | rfl
          · exact a8 b hb
          · have j : ¬ (Rs.idx c.input index = 13 ∨ Rs.idx c.input index = 10) := j
            exact ⟨fun k => j (.inr k), fun k => j (.inl k)⟩
    · rintro i ⟨start, around, index⟩ s' hs h
      refine q2_ite h (fun _ h => by cases h; exact hs) (fun k h => ?_)
      exact q2_ite h (fun _ h => q2_ite h (fun _ h => by cases h; exact hs) (fun j h => by cases h)) (fun j h => by cases h)
    · show Around c (start0, #[], start0)
      rw [s0]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl, by dsimp only; omega, by dsimp only; omega,
        by simp [Rs.slice], by simp⟩
  · rintro ⟨start, around, index⟩ ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    dsimp only at a1 a2 a3 a4 a5 a6 a7 a8
    refine ⟨reason, start, index, a1, a2, a4, a5, by omega, by rw [← a7]; exact a8, ?_⟩
    rw [← h, ← a7]
    have e1 : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (n - start)) = ((c.last_success - start).toNat : Int) := by
      show max 0 (min (2 ^ 64 - 1) (c.last_success - start)) = _
      rw [min_eq_right (by omega)]; omega
    dsimp only
    rw [e1]
    have e2 : ∀ (x : Array Int) (k : Nat), Rs.slice x 0 (Int.ofNat x.size + (k : Int)) ++ Array.replicate ((Int.ofNat x.size + (k : Int)).toNat - x.size) 32 =
        x ++ Array.replicate k (32 : Int) := by
      intro x k
      have : (Int.ofNat x.size + (k : Int)).toNat = x.size + k := by simp; omega
      have big : x.extract 0 (x.size + k) = x := by rw [Array.extract_eq_self_iff]; right; exact ⟨rfl, by omega⟩
      simp only [Rs.slice, this, Int.toNat_zero, big]; simp
    rw [e2]
    simp only [Array.push_eq_append]
    rfl

/-! ## The two lexers -/

private theorem q2_at (c : Context) (e : Int) (h0 : 0 ≤ e) (h : c.at' (α := α) e ≠ 0) : e < c.input.size := by
  by_contra k
  apply h
  unfold Context.at' Rs.getO
  rw [Array.getElem?_eq_none (by omega)]
  rfl

/-- A loop that moves one byte on while a condition holds that the end of the text does not have. -/
private theorem q2_run_list (c : Context) (cond : Int → Prop) [DecidablePred cond] (l : List Nat) (lo e : Int) (h0 : 0 ≤ lo) (h : lo ≤ e) (hs : e ≤ c.input.size)
    (hc : ∀ e, cond e → c.at' (α := α) e ≠ 0) :
    (fun r : Int => lo ≤ r ∧ r ≤ c.input.size)
      (forIn (m := Id) l e fun _ (e : Int) => if ¬ cond e then pure (.done e) else pure (.yield (e + 1))) := by
  refine or_self_iff.mp (list_inv_id _ _ (fun e => lo ≤ e ∧ e ≤ c.input.size) (fun e => lo ≤ e ∧ e ≤ c.input.size) ?_ ?_ _ ⟨h, hs⟩)
  · intro i s s' hs h
    refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
    cases h
    have := q2_at (α := α) c s (h0.trans hs.1) (hc s (not_not.mp k))
    exact ⟨by omega, by omega⟩
  · intro i s s' hs h
    exact q2_ite h (fun _ h => by cases h; exact hs) (fun k h => by cases h)

private theorem q2_run (c : Context) (cond : Int → Prop) [DecidablePred cond] (n : Nat) (lo e : Int) (h0 : 0 ≤ lo) (h : lo ≤ e) (hs : e ≤ c.input.size)
    (hc : ∀ e, cond e → c.at' (α := α) e ≠ 0) :
    (fun r : Int => lo ≤ r ∧ r ≤ c.input.size)
      (forIn (m := Id) [0:n] e fun _ (e : Int) => if ¬ cond e then pure (.done e) else pure (.yield (e + 1))) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact q2_run_list (α := α) c cond _ lo e h0 h hs hc

/-- The same loop, when the condition holds at its start: it moves. -/
private theorem q2_run_first (c : Context) (cond : Int → Prop) [DecidablePred cond] (n : Nat) (e : Int) (h0 : 0 ≤ e)
    (hc : ∀ e, cond e → c.at' (α := α) e ≠ 0) (he : cond e) :
    (fun r : Int => e + 1 ≤ r ∧ r ≤ c.input.size)
      (forIn (m := Id) [0:n + 1] e fun _ (e : Int) => if ¬ cond e then pure (.done e) else pure (.yield (e + 1))) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have : List.range' 0 (Std.Legacy.Range.size [0:n + 1]) 1 = 0 :: List.range' 1 n 1 := by simp [Std.Legacy.Range.size, List.range'_succ]
  rw [this, List.forIn_cons, ite_eq_right (not_not.mpr he)]
  exact q2_run_list (α := α) c cond _ (e + 1) (e + 1) (by omega) le_rfl (q2_at (α := α) c e h0 (hc e he)) hc

/-- A keyword is found only where one of the list is written, whatever its capitals, inside the text and with no letter after it;
the lexer then stands just after it, and it does not move when none is found. -/
theorem q2_keyword (c c' : Context) (start : Int) (l : Array (String × Int)) (r : Option Int) (h : c.keyword (α := α) start l = (r, c')) :
    (r = none ∧ c' = c) ∨ ∃ name code, (name, code) ∈ l ∧ r = some code ∧ c' = { c with next := start + Rs.slen name } ∧
      start + Rs.slen name ≤ c.input.size ∧
      (Rs.slice c.input start (start + Rs.slen name)).map Rs.lowerI = (Rs.bytes name).map Rs.lowerI ∧
      Rs.isAlpha (c.at' (α := α) (start + Rs.slen name)) = false := by
  unfold Context.keyword at h
  simp only [Id.run, pure] at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · split at h
    · next q e =>
      obtain ⟨name, code⟩ := q
      cases h
      have m := Array.mem_of_find?_eq_some e
      have p := Array.find?_some e
      simp only [Bool.and_eq_true] at p
      obtain ⟨p1, p2⟩ := p
      unfold Context.starts_with_ignore_case at p1
      split at p1
      · next k =>
        refine .inr ⟨name, code, m, rfl, rfl, k.2, by simpa using p1, by simpa using p2⟩
      · simp at p1
    · cases h; exact .inl ⟨rfl, rfl⟩

/-- What a lexer does to the text: it stays inside, keeps the text, never goes back, and a token that is not the end takes at
least one byte. -/
def Lexed (c : Context) (r : Int × Context) : Prop :=
  Inside r.2 ∧ r.2.input = c.input ∧ c.next ≤ r.2.last_success ∧ (r.1 ≠ -1 → r.2.last_success < r.2.next)

/-- The keyword branch of the two lexers. -/
private theorem q2_after_keyword (c c0 c1 : Context) (start : Int) (l : Array (String × Int)) (code : Int) (hc : Inside c)
    (hl : ∀ q ∈ l, 0 < Rs.slen q.1) (e0 : c0 = { c with last_success := start }) (h1 : c.next ≤ start)
    (h : c0.keyword (α := α) start l = (some code, c1)) : Lexed c (code, c1) := by
  subst e0
  obtain ⟨a1, a2, a3, a4⟩ := hc
  rcases q2_keyword _ _ _ _ _ h with ⟨k, -⟩ | ⟨name, code', m, -, rfl, k, -, -⟩
  · cases k
  · have := hl _ m
    dsimp only at this k
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega, k, a4⟩, rfl, h1, fun _ => by dsimp only; omega⟩

private theorem q2_no_keyword (c c' : Context) (start : Int) (l : Array (String × Int)) (o : Option Int) (h : c.keyword (α := α) start l = (o, c'))
    (no : ∀ code, o = some code → False) : c' = c := by
  rcases q2_keyword _ _ _ _ _ h with ⟨-, k⟩ | ⟨_, code, -, k, -⟩
  · exact k
  · exact absurd k (no code)

/-- The lexer of WKT 1. -/
theorem q2_lex1 (c : Context) (hc : Inside c) : Lexed c (wkt1.lex (α := α) c) := by
  generalize e : wkt1.lex (α := α) c = r
  obtain ⟨a1, a2, a3, a4⟩ := id hc
  unfold wkt1.lex at e
  extract_lets c0 s0 at e
  refine q2_bind (fun r : Int => c.next ≤ r ∧ r ≤ c.input.size) e (q2_run (α := α) c (fun s => decide (c.at' (α := α) s = 32 ∨ c.at' (α := α) s = 9 ∨ c.at' (α := α) s = 10 ∨
    c.at' (α := α) s = 13) = true) Rs.loopFuel c.next c.next (by omega) le_rfl a3 ?_) ?_
  · intro s h k
    rw [k] at h; exact absurd h (by decide)
  rintro start ⟨h1, h2⟩ e
  extract_lets cs c1 first ce at e
  have at1 : first = c.at' (α := α) start := rfl
  refine q2_ite e (fun _ e => ?_) (fun hf e => ?_)
  · cases e
    exact ⟨⟨by show 0 ≤ start; omega, le_rfl, h2, a4⟩, rfl, h1, fun k => absurd rfl k⟩
  have fin : ∀ (tok stop : Int) , start < stop → stop ≤ c.input.size →
      Lexed c (tok, ({ input := c.input, next := stop, last_success := start } : Context)) := fun tok stop k1 k2 =>
    ⟨⟨by show 0 ≤ start; omega, by show start ≤ stop; omega, k2, a4⟩, rfl, h1, fun _ => k1⟩
  have hs : start < c.input.size := q2_at (α := α) c start (by omega) hf
  split at e
  rename_i o c2 hk
  have hk' := hk
  split at e
  · next code =>
    cases e
    exact q2_after_keyword c c1 _ start _ code hc (by unfold wkt1_tables.KEYWORDS; decide) rfl h1 hk
  · next no =>
    have hn := q2_no_keyword c1 c2 _ _ _ hk no
    obtain rfl : c2 = c1 := hn
    have dig : ∀ lo e : Int, start < lo → lo ≤ e → e ≤ c.input.size → (fun r : Int => lo ≤ r ∧ r ≤ c.input.size)
        (forIn (m := Id) [0:Rs.loopFuel] e fun _ (e : Int) => if ¬ Rs.isDigit (c.at' (α := α) e) = true then pure (.done e) else pure (.yield (e + 1))) := by
      intro lo e k1 k2 k3
      refine q2_run (α := α) c (fun s => Rs.isDigit (c.at' (α := α) s) = true) Rs.loopFuel lo e (by omega) k2 k3 ?_
      intro s h k
      rw [k] at h; exact absurd h (by decide)
    have one : ∀ e : Int, 0 ≤ e → c.at' (α := α) e ≠ 0 → e + 1 ≤ c.input.size := fun e k1 k2 => q2_at (α := α) c e k1 k2
    refine q2_ite e (fun _ e => ?_) (fun hq e => q2_ite e (fun hd e => ?_) (fun hd e => q2_ite e (fun ha e => ?_) (fun ha e => ?_)))
    · refine q2_bind (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) e (q2_run (α := α) c (fun s => c.at' (α := α) s ≠ 0 ∧ c.at' (α := α) s ≠ 34)
        Rs.loopFuel (start + 1) (start + 1) (by omega) le_rfl (by omega) (fun s h => h.1)) ?_
      rintro stop ⟨k1, k2⟩ e
      refine q2_ite e (fun _ e => ?_) (fun hz e => ?_) <;> cases e
      · exact fin _ _ (by omega) k2
      · exact fin _ _ (by omega) (one stop (by omega) hz)
    · extract_lets jD jE jB jA at e
      have hD : ∀ e2 : Int, start + 1 ≤ e2 → e2 ≤ c.input.size → jD () e2 = r → Lexed c r := by
        intro e2 k5 k6 e
        cases e
        exact fin _ _ (by omega) k6
      clear_value jD
      have hE : ∀ e2 : Int, start + 1 ≤ e2 → e2 ≤ c.input.size → jE () e2 = r → Lexed c r := by
        intro e2 k5 k6 e
        unfold jE at e
        refine q2_bind (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) e (dig (start + 1) e2 (by omega) k5 k6) ?_
        rintro e5 ⟨k8, k9⟩ e
        exact hD _ k8 k9 e
      clear_value jE
      have hB : ∀ e2 : Int, start + 1 ≤ e2 → e2 ≤ c.input.size → jB () e2 = r → Lexed c r := by
        intro e2 k5 k6 e
        unfold jB at e
        refine q2_ite e (fun hx e => ?_) (fun _ e => hD e2 k5 k6 e)
        have k7 := one e2 (by omega) (by
          intro k
          have hx : decide (c.at' (α := α) e2 = 101 ∨ c.at' (α := α) e2 = 69) = true := hx
          rw [k] at hx; exact absurd hx (by decide))
        refine q2_ite e (fun hx e => ?_) (fun _ e => hE _ (by omega) k7 e)
        have k8 := one (e2 + 1) (by omega) (by
          intro k
          have hx : decide (c.at' (α := α) (e2 + 1) = 45 ∨ c.at' (α := α) (e2 + 1) = 43) = true := hx
          rw [k] at hx; exact absurd hx (by decide))
        exact hE _ (by omega) k8 e
      clear_value jB
      have hA : ∀ e0 : Int, (start < e0 ∨ (e0 = start ∧ Rs.isDigit first = true)) → e0 ≤ c.input.size → jA () e0 = r → Lexed c r := by
        intro e0 k1 k2 e
        unfold jA at e
        have loop : (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size)
            (forIn (m := Id) [0:Rs.loopFuel] e0 fun _ (e : Int) => if ¬ Rs.isDigit (c.at' (α := α) e) = true then pure (.done e) else pure (.yield (e + 1))) := by
          rcases k1 with k1 | ⟨rfl, k1⟩
          · exact dig (start + 1) e0 (by omega) (by omega) k2
          · refine q2_run_first (α := α) c (fun s => Rs.isDigit (c.at' (α := α) s) = true) 999999 e0 (by omega) ?_ k1
            intro s h k
            rw [k] at h; exact absurd h (by decide)
        refine q2_bind (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) e loop ?_
        rintro e1 ⟨k3, k4⟩ e
        refine q2_ite e (fun hx e => ?_) (fun _ e => hB e1 k3 k4 e)
        have k7 := one e1 (by omega) (by
          intro k
          have hx : c.at' (α := α) e1 = 46 := hx
          rw [k] at hx; exact absurd hx (by decide))
        refine q2_bind (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) e (dig (start + 1) (e1 + 1) (by omega) (by omega) k7) ?_
        rintro e5 ⟨k8, k9⟩ e
        exact hB _ k8 k9 e
      clear_value jA
      refine q2_ite e (fun _ e => hA (start + 1) (.inl (by omega)) (by omega) e) (fun hx e => hA start (.inr ⟨rfl, ?_⟩) h2 e)
      rcases hd with hd | hd
      · exact absurd hd.1 hx
      · exact hd
    · refine q2_bind (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) e (q2_run (α := α) c (fun s => Rs.isAlpha (c.at' (α := α) s) = true)
        Rs.loopFuel (start + 1) (start + 1) (by omega) le_rfl (by omega) ?_) ?_
      · intro s h k
        rw [k] at h; exact absurd h (by decide)
      rintro stop ⟨k1, k2⟩ e
      cases e
      exact fin _ _ (by omega) k2
    · have k : ∃ tok, c1.single_char (α := α) cs = (tok, { c1 with next := cs + 1 }) := by
        unfold Context.single_char
        simp only [Id.run, pure]
        split <;> exact ⟨_, rfl⟩
      obtain ⟨tok, k⟩ := k
      rw [k] at e
      cases e
      exact fin tok (start + 1) (by omega) (by omega)

/-- The lexer of WKT 2. -/
theorem q2_lex2 (c : Context) (hc : Inside c) : Lexed c (wkt2.lex (α := α) c) := by
  generalize e : wkt2.lex (α := α) c = r
  obtain ⟨a1, a2, a3, a4⟩ := id hc
  unfold wkt2.lex at e
  extract_lets c0 s0 at e
  refine q2_bind (fun r : Int => c.next ≤ r ∧ r ≤ c.input.size) e (q2_run (α := α) c (fun s => decide (c.at' (α := α) s = 32 ∨ c.at' (α := α) s = 9 ∨ c.at' (α := α) s = 10 ∨
    c.at' (α := α) s = 13) = true) Rs.loopFuel c.next c.next (by omega) le_rfl a3 ?_) ?_
  · intro s h k
    rw [k] at h; exact absurd h (by decide)
  rintro start ⟨h1, h2⟩ e
  extract_lets cs c1 first ce at e
  refine q2_ite e (fun _ e => ?_) (fun hf e => ?_)
  · cases e
    exact ⟨⟨by show 0 ≤ start; omega, le_rfl, h2, a4⟩, rfl, h1, fun k => absurd rfl k⟩
  have fin : ∀ (tok stop : Int) , start < stop → stop ≤ c.input.size →
      Lexed c (tok, ({ input := c.input, next := stop, last_success := start } : Context)) := fun tok stop k1 k2 =>
    ⟨⟨by show 0 ≤ start; omega, by show start ≤ stop; omega, k2, a4⟩, rfl, h1, fun _ => k1⟩
  have hs : start < c.input.size := q2_at (α := α) c start (by omega) hf
  have one : ∀ e : Int, 0 ≤ e → c.at' (α := α) e ≠ 0 → e + 1 ≤ c.input.size := fun e k1 k2 => q2_at (α := α) c e k1 k2
  split at e
  rename_i o c2 hk
  split at e
  · next code =>
    cases e
    exact q2_after_keyword c c1 _ start _ code hc (by unfold wkt2_tables.KEYWORDS; decide +kernel) rfl h1 hk
  · next no =>
    have hn := q2_no_keyword c1 c2 _ _ _ hk no
    obtain rfl : c2 = c1 := hn
    refine q2_ite e (fun _ e => q2_ite e (fun _ e => ?_) (fun _ e => ?_)) (fun _ e => q2_ite e (fun _ e => ?_) (fun _ e => q2_ite e (fun _ e => ?_) (fun _ e => ?_)))
    · cases e
      exact fin _ (start + 1) (by omega) (by omega)
    · refine q2_bind (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) e (q2_run (α := α) c (fun s => Rs.isDigit (c.at' (α := α) s) = true)
        Rs.loopFuel (start + 1) (start + 1) (by omega) le_rfl (by omega) ?_) ?_
      · intro s h k
        rw [k] at h; exact absurd h (by decide)
      rintro stop ⟨k1, k2⟩ e
      cases e
      exact fin _ _ (by omega) k2
    · refine q2_bind (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) e (or_self_iff.mp (range_inv_id _ _
        (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) (fun r : Int => start + 1 ≤ r ∧ r ≤ c.input.size) ?_ ?_ _ ⟨le_rfl, show start + 1 ≤ _ by omega⟩)) ?_
      · rintro i s s' ⟨k1, k2⟩ h
        refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
        have k3 := one s (by omega) (not_not.mp k)
        refine q2_ite h (fun _ h => q2_ite h (fun k' h => ?_) (fun _ h => by cases h)) (fun _ h => ?_)
        · have k4 := one (s + 1) (by omega) (by
            intro k
            have k' : c.at' (α := α) (s + 1) = 34 := k'
            rw [k] at k'; exact absurd k' (by decide))
          cases h
          exact ⟨by omega, by omega⟩
        · cases h
          exact ⟨by omega, by omega⟩
      · rintro i s s' hs h
        refine q2_ite h (fun _ h => by cases h; exact hs) (fun k h => ?_)
        exact q2_ite h (fun _ h => q2_ite h (fun k' h => by cases h) (fun _ h => by cases h; exact hs)) (fun _ h => by cases h)
      rintro stop ⟨k1, k2⟩ e
      refine q2_ite e (fun _ e => ?_) (fun hz e => ?_) <;> cases e
      · exact fin _ _ (by omega) k2
      · exact fin _ _ (by omega) (one stop (by omega) hz)
    · extract_lets rest at e
      split at e
      · next offset he =>
        obtain ⟨n, he2, rfl⟩ := Option.map_eq_some_iff.mp he
        have hn := (Array.findIdx?_eq_some_iff_getElem.mp he2).1
        have hr : rest.size = c.input.size - start.toNat := by
          show (c.input.extract start.toNat (Int.ofNat c.input.size).toNat).size = _
          simp
        have hw : (Rs.windowsA rest (Int.ofNat (wkt2.END_PRINTED_QUOTE (α := α)).size)).size =
            rest.size + 1 - (wkt2.END_PRINTED_QUOTE (α := α)).size := by simp [Rs.windowsA]
        have h3 : (wkt2.END_PRINTED_QUOTE (α := α)).size = 3 := by unfold wkt2.END_PRINTED_QUOTE; decide +kernel
        have h3' : Int.ofNat (wkt2.END_PRINTED_QUOTE (α := α)).size = 3 := by rw [h3]; rfl
        rw [hw, h3, hr] at hn
        cases e
        have := fin (wkt2_tables.T_STRING (α := α)) (start + Int.ofNat n + Int.ofNat (wkt2.END_PRINTED_QUOTE (α := α)).size)
          (by rw [h3']; simp only [Int.ofNat_eq_natCast]; omega) (by rw [h3']; simp only [Int.ofNat_eq_natCast]; omega)
        exact this
      · cases e
        exact fin _ _ hs le_rfl
    · have k : ∃ tok, c1.single_char (α := α) cs = (tok, { c1 with next := cs + 1 }) := by
        unfold Context.single_char
        simp only [Id.run, pure]
        split <;> exact ⟨_, rfl⟩
      obtain ⟨tok, k⟩ := k
      rw [k] at e
      cases e
      exact fin tok (start + 1) (by omega) (by omega)

/-! ## The parser -/

/-- The state of the loop of `yyparse`. -/
private abbrev Q2State := Option (Option (Array Int) × Context) × Context × Array Int × Int × Int × Int × Option (Array Int)

private def Said (input : Array Int) (m : Option (Array Int)) : Prop :=
  ∀ x, m = some x → ∃ n : Int, 0 ≤ n ∧ n ≤ input.size ∧ Message input n x

private def Going (input : Array Int) (s : Q2State) : Prop :=
  s.1 = none ∧ Inside s.2.1 ∧ s.2.1.input = input ∧ Said input s.2.2.2.2.2.2

private def Stopped (input : Array Int) (s : Q2State) : Prop := ∃ m c, s.1 = some (m, c) ∧ Said input m

private def Turn (input : Array Int) : ForInStep Q2State → Prop
  | .yield s => Going input s
  | .done s => Stopped input s

private theorem q2_said_error (c : Context) (input : Array Int) (reason : String) (hc : Inside c) (e : c.input = input) :
    Said input (some (c.error (α := α) reason)) := by
  rintro x ⟨⟩
  subst e
  exact ⟨c.last_success, hc.1, hc.2.1.trans hc.2.2.1, q2_error c reason hc⟩

/-- **Whatever its tables, the parser refuses with a message that shows a place of the text.** -/
theorem q2_yyparse (t : Tables) (c : Context) (second : Bool) (m : Array Int) (hc : Inside c) (h : (yyparse (α := α) t c second).1 = some m) :
    ∃ n : Int, 0 ≤ n ∧ n ≤ c.input.size ∧ Message c.input n m := by
  generalize e : yyparse (α := α) t c second = r at h
  unfold yyparse at e
  extract_lets c0 stack0 state0 char0 none0 _ _ three dflt eof at e
  have turn : ∀ (f : Nat → Q2State → Id (ForInStep Q2State)), (∀ i s r, Going c.input s → f i s = r → Turn c.input r) →
      Going c.input (forIn (m := Id) [0:Rs.loopFuel] (none, c, stack0, state0, char0, state0, none0) f) ∨
        Stopped c.input (forIn (m := Id) [0:Rs.loopFuel] (none, c, stack0, state0, char0, state0, none0) f) := by
    intro f hf
    refine range_inv_id _ f (Going c.input) (Stopped c.input) ?_ ?_ _ ⟨rfl, hc, rfl, fun x k => by cases k⟩
    · intro i s s' h1 h2; exact hf i s _ h1 h2
    · intro i s s' h1 h2; exact hf i s _ h1 h2
  refine q2_bind (fun s : Q2State => Going c.input s ∨ Stopped c.input s) e (turn _ ?_) ?_
  · clear e turn
    rintro i ⟨ret, ctx, stack, state, char, status, msg⟩ r ⟨h1, h2, h3, h4⟩ e
    dsimp only at h1 h2 h3 h4
    subst h1
    have say : ∀ s, Turn c.input (.done (some (none, ctx), s)) := fun s => ⟨none, ctx, rfl, fun x k => by cases k⟩
    extract_lets x0 ctx1 x1 st x2 ys x3 yc x4 es msg1 es1 t8 jM jT at e
    have hM : ∀ (k : Context) (ch : Int) (step : Step), Inside k → k.input = c.input → jM () k ch step = r → Turn c.input r := by
      intro k ch step k1 k2 e
      have go : ∀ (m : Option (Array Int)) (s : Array Int) (a b d : Int), Said c.input m →
          Turn c.input (.yield (none, k, s, a, b, d, m)) := fun m s a b d hm => ⟨rfl, k1, k2, hm⟩
      unfold jM at e
      extract_lets step' jR at e
      have hR : ∀ s a b d rule, jR () s a b d rule = r → Turn c.input r := by
        intro s a b d rule e
        unfold jR at e
        refine q2_ite e (fun _ e => ?_) (fun _ e => ?_)
        · cases e; exact go _ _ _ _ _ h4
        · extract_lets tok jS at e
          have hS : ∀ m, Said c.input m → jS () m = r → Turn c.input r := by
            intro m hm e
            unfold jS at e
            extract_lets jL at e
            have hL : ∀ ch, jL () ch = r → Turn c.input r := by
              intro ch e
              unfold jL at e
              refine q2_bind (fun s : Option (Option (Array Int) × Context) × Array Int × Int × Int => s.1 = none ∨ s.1 = some (m, k)) e ?_ ?_
              · refine or_self_iff.mp (range_inv_id _ _ (fun s : Option (Option (Array Int) × Context) × Array Int × Int × Int => s.1 = none ∨ s.1 = some (m, k))
                  (fun s : Option (Option (Array Int) × Context) × Array Int × Int × Int => s.1 = none ∨ s.1 = some (m, k)) ?_ ?_ _ (.inl rfl))
                · intro i s s' _ e
                  dsimp only at e
                  split at e
                  · cases e
                  · exact q2_ite e (fun _ e => by cases e) (fun _ e => by cases e; exact .inl rfl)
                · intro i s s' _ e
                  dsimp only at e
                  split at e
                  · cases e; exact .inl rfl
                  · exact q2_ite e (fun _ e => by cases e; exact .inr rfl) (fun _ e => by cases e)
              · rintro ⟨ret, s⟩ hs e
                rcases hs with hs | hs <;> (have hs : ret = _ := hs; subst hs; cases e)
                · exact go _ _ _ _ _ hm
                · exact ⟨m, k, rfl, hm⟩
            clear_value jL
            refine q2_ite e (fun _ e => q2_ite e (fun _ e => ?_) (fun _ e => q2_ite e (fun _ e => hL _ e) (fun _ e => hL _ e))) (fun _ e => hL _ e)
            cases e
            exact ⟨m, k, rfl, hm⟩
          clear_value jS
          exact q2_ite e (fun _ e => hS _ (q2_said_error k _ _ k1 k2) e) (fun _ e => hS _ h4 e)
      clear_value jR step'
      split at e
      · refine q2_ite e (fun _ e => ?_) (fun _ e => ?_) <;> (cases e; exact go _ _ _ _ _ h4)
      · exact hR _ _ _ _ _ e
      · exact hR _ _ _ _ _ e
    clear_value jM
    have hT : ∀ (k : Context) (ch : Int), Inside k → k.input = c.input → jT () k ch = r → Turn c.input r := by
      intro k ch k1 k2 e
      unfold jT at e
      extract_lets jU at e
      have hU : ∀ a b, jU () a b = r → Turn c.input r := by
        intro a b e
        unfold jU at e
        dsimp only at e
        split at e
        · exact hM _ _ _ k1 k2 e
        · next y hy =>
          refine q2_ite e (fun _ e => hM _ _ _ k1 k2 e) (fun _ e => ?_)
          rw [hy] at e
          exact hM _ _ _ k1 k2 e
        · next n1 n2 =>
          cases hh : t.action (α := α) ys b with
          | none => exact absurd hh n1
          | some y => exact absurd hh (n2 y)
      clear_value jU
      exact q2_ite e (fun _ e => hU _ _ e) (fun _ e => hU _ _ e)
    clear_value jT
    refine q2_ite e (fun _ e => ?_) (fun _ e => q2_ite e (fun _ e => ?_) (fun _ e => q2_ite e (fun _ e => hM _ _ _ h2 h3 e)
      (fun _ e => q2_ite e (fun _ e => q2_ite e (fun _ e => ?_) (fun _ e => ?_)) (fun _ e => hT _ _ h2 h3 e))))
    · cases e
      exact ⟨_, _, rfl, q2_said_error ctx _ _ h2 h3⟩
    · cases e
      exact say _
    · have l : Lexed ctx (wkt2.lex (α := α) ctx1) := q2_lex2 (α := α) ctx h2
      generalize wkt2.lex (α := α) ctx1 = lx at l e
      obtain ⟨a, b⟩ := lx
      exact hT b a l.1 (l.2.1.trans h3) e
    · have l : Lexed ctx (wkt1.lex (α := α) ctx1) := q2_lex1 (α := α) ctx h2
      generalize wkt1.lex (α := α) ctx1 = lx at l e
      obtain ⟨a, b⟩ := lx
      exact hT b a l.1 (l.2.1.trans h3) e
  · rintro ⟨ret, s⟩ h1 e
    rcases h1 with h1 | ⟨m', c', h1, h2⟩
    · have : ret = none := h1.1
      subst this
      have e : (default : Option (Array Int) × Context) = r := e
      subst e
      cases h
    · have : ret = some (m', c') := h1
      subst this
      have e : (m', c') = r := e
      subst e
      exact h2 m h

/-- The parsers of the two editions on a whole text: what they answer to a text of less than 2^63 bytes is nothing (accepted), or
a message with a caret at a place of the text. -/
theorem q2_parse (w : String) (hw : (Rs.bytes w).size ≤ 2 ^ 63) (m : Array Int)
    (h : wkt1_parse (α := α) w = some m ∨ wkt2_parse (α := α) w = some m) :
    ∃ n : Int, 0 ≤ n ∧ n ≤ (Context.new (α := α) w).input.size ∧ Message (Context.new (α := α) w).input n m := by
  have hc : Inside (Context.new (α := α) w) := by
    have s : (Context.new (α := α) w).input.size ≤ (Rs.bytes w).size := by
      unfold Context.new Rs.slice
      dsimp only
      rw [Array.size_extract]; omega
    exact ⟨le_refl (0 : Int), le_refl (0 : Int), Int.natCast_nonneg _, s.trans hw⟩
  rcases h with h | h
  · unfold wkt1_parse at h
    generalize wkt1_tables.TABLES (α := α) = T at h
    exact q2_yyparse T _ false m hc h
  · unfold wkt2_parse at h
    generalize wkt2_tables.TABLES (α := α) = T at h
    exact q2_yyparse T _ true m hc h

end ProjModel.Q2Grammar
