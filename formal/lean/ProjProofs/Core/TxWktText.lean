import ProjProofs.Reals
import ProjModel.Gen.crs_text

/-! # A WKT text of names and nodes, written then read by `parse_wkt` -/

namespace ProjModel.TxWktText

open ProjModel Gen.crs_text

/-- The loop body `step`, from `s`, stops on `t` after `k` turns. -/
inductive Reach {σ : Type} {m : Type → Type} [Monad m] (step : σ → m (ForInStep σ)) : ℕ → σ → σ → Prop
  | done {s t : σ} : step s = pure (.done t) → Reach step 0 s t
  | next {k : ℕ} {s u t : σ} : step s = pure (.yield u) → Reach step k u t → Reach step (k + 1) s t

theorem reach_list {σ ι : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {step : σ → m (ForInStep σ)} {k : ℕ}
    {s t : σ} (h : Reach step k s t) (l : List ι) (hl : k < l.length) :
    forIn l s (fun _ s => step s) = pure t := by
  induction h generalizing l with
  | done h =>
    cases l with
    | nil => simp at hl
    | cons a l => simp [List.forIn_cons, h]
  | next h _ ih =>
    cases l with
    | nil => simp at hl
    | cons a l => simp only [List.forIn_cons, h, pure_bind]; exact ih l (by simpa using hl)

theorem reach_loop {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {step : σ → m (ForInStep σ)} {k : ℕ}
    {s t : σ} (h : Reach step k s t) (hk : k < Rs.loopFuel) :
    forIn [0:Rs.loopFuel] s (fun _ s => step s) = pure t := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact reach_list h _ (by simpa [Std.Legacy.Range.size] using hk)

theorem slen_ofList (l : List Char) : Rs.slen (String.ofList l) = (Rs.bytesOf l : Int) := by
  have : (String.ofList l).utf8ByteSize = Rs.bytesOf l := by
    induction l with
    | nil => rfl
    | cons c r ih =>
      rw [show String.ofList (c :: r) = String.singleton c ++ String.ofList r by
        rw [show c :: r = [c] ++ r from rfl, String.ofList_append, ← String.singleton_eq_ofList]]
      rw [String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton]
      simp [Rs.bytesOf]
  unfold Rs.slen; exact_mod_cast this

theorem takeBytes_append (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem sliceStr_mid (a b c : List Char) :
    Rs.sliceStr (String.ofList (a ++ b ++ c)) (Rs.bytesOf a) (Rs.bytesOf a + Rs.bytesOf b) = String.ofList b := by
  unfold Rs.sliceStr Rs.getStr
  rw [ite_eq_right (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)]
  have h1 : ((Rs.bytesOf a : Int) + Rs.bytesOf b).toNat = Rs.bytesOf (a ++ b) := by
    unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; omega
  have h2 : Rs.takeBytes (a ++ b ++ c) (Rs.bytesOf (a ++ b)) = some (a ++ b) := takeBytes_append _ _
  have h3 : Rs.takeBytes (a ++ b ++ c) (Rs.bytesOf a) = some a := by
    rw [List.append_assoc]; exact takeBytes_append _ _
  rw [List.append_assoc] at h2 h3
  rw [String.toList_ofList, h1, Int.toNat_natCast, List.append_assoc a b c, h2, h3]
  simp

/-- A name as WKT writes it between quotes: each quote doubled. -/
def esc : List Char → List Char
  | [] => []
  | c :: r => if c = '"' then '"' :: '"' :: esc r else c :: esc r

theorem rest_from (a b : List Char) :
    Rs.sliceStr (String.ofList (a ++ b)) (Rs.bytesOf a) (Rs.slen (String.ofList (a ++ b))) = String.ofList b := by
  have h := sliceStr_mid a b []
  rw [List.append_nil] at h
  have hs : Rs.slen (String.ofList (a ++ b)) = (Rs.bytesOf a : Int) + Rs.bytesOf b := by
    rw [slen_ofList]; unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; push_cast; ring
  rw [hs]; exact h

def at_ (text : String) (pre : List Char) : Gen.crs_text.WktParser := { text := text, index := (Rs.bytesOf pre : Int) }

theorem bump_char (pre r : List Char) (c : Char) :
    Gen.crs_text.WktParser.bump (α := ℝ) (at_ (String.ofList (pre ++ c :: r)) pre)
      = (some c, at_ (String.ofList (pre ++ c :: r)) (pre ++ [c])) := by
  unfold Gen.crs_text.WktParser.bump at_
  have h : Rs.getO (Rs.chars (String.ofList (c :: r))) 0 = some c := by
    simp [Rs.getO, Rs.chars]
  simp only [rest_from, h]
  have e : (Rs.bytesOf pre : Int) + Int.ofNat c.utf8Size = (Rs.bytesOf (pre ++ [c]) : Int) := by
    unfold Rs.bytesOf; simp
  simp only [e]
  rfl

abbrev SState := Option (String × Gen.crs_text.WktParser) × Gen.crs_text.WktParser × String

noncomputable def sstep (s : SState) : Except String (ForInStep SState) :=
  let b := Gen.crs_text.WktParser.bump (α := ℝ) s.2.1
  match b.1 with
  | some '"' =>
    if (Rs.startsWith (Rs.sliceStr b.2.text b.2.index (Rs.slen b.2.text)) (Rs.pChar '"')) = true then
      pure (.yield (none, { b.2 with index := b.2.index + 1 }, s.2.2.push '"'))
    else pure (.done (some (s.2.2, b.2), b.2, s.2.2))
  | some ch => pure (.yield (none, b.2, s.2.2.push ch))
  | none => do
    throw "WKT string is not closed"
    pure (.yield (none, b.2, s.2.2))

theorem string_run (text : String) (rest : List Char) (hr : rest.head? ≠ some '"') (v pre : List Char)
    (ht : text = String.ofList (pre ++ (esc v ++ '"' :: rest))) (out : String) (l : List ℕ) (hl : v.length < l.length) :
    ∃ p s, (forIn l ((none, at_ text pre, out) : SState) (fun _ s => sstep s) : Except String SState)
      = .ok (some (String.ofList (out.toList ++ v), at_ text (pre ++ esc v ++ ['"'])), p, s) := by
  induction v generalizing pre out l with
  | nil =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      simp only [esc, List.nil_append] at ht
      have hb := bump_char pre rest '"'
      rw [← ht] at hb
      have hrest : Rs.startsWith (Rs.sliceStr text (Rs.bytesOf (pre ++ ['"'])) (Rs.slen text)) (Rs.pChar '"') = false := by
        have e : text = String.ofList ((pre ++ ['"']) ++ rest) := by rw [ht]; simp
        rw [e, rest_from]
        unfold Rs.startsWith
        rw [String.toList_ofList]
        cases rest with
        | nil => rfl
        | cons d t =>
          have : d ≠ '"' := by simpa using hr
          simp [Rs.pChar, Rs.pFn, this]
      have hs : sstep (none, at_ text pre, out)
          = .ok (.done (some (out, at_ text (pre ++ ['"'])), at_ text (pre ++ ['"']), out)) := by
        unfold sstep
        simp only [hb]
        rw [ite_eq_right (by
          show ¬ Rs.startsWith (Rs.sliceStr text (Rs.bytesOf (pre ++ ['"'])) (Rs.slen text)) _ = true
          rw [hrest]; simp)]
        rfl
      rw [List.forIn_cons, hs]
      exact ⟨at_ text (pre ++ ['"']), out, by simp [esc]; rfl⟩
  | cons c v ih =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      have hl' : v.length < l.length := by simpa using hl
      by_cases hc : c = '"'
      · subst hc
        simp only [esc, ite_true, List.cons_append] at ht
        have hb := bump_char pre ('"' :: (esc v ++ '"' :: rest)) '"'
        rw [← ht] at hb
        have hq : Rs.startsWith (Rs.sliceStr text (Rs.bytesOf (pre ++ ['"'])) (Rs.slen text)) (Rs.pChar '"') = true := by
          have e : text = String.ofList ((pre ++ ['"']) ++ ('"' :: (esc v ++ '"' :: rest))) := by rw [ht]; simp
          rw [e, rest_from]
          unfold Rs.startsWith
          rw [String.toList_ofList]
          simp [Rs.pChar, Rs.pFn]
        have hi : ({ at_ text (pre ++ ['"']) with index := (at_ text (pre ++ ['"'])).index + 1 } : Gen.crs_text.WktParser)
            = at_ text (pre ++ ['"', '"']) := by
          unfold at_
          have h1 : Char.utf8Size '"' = 1 := by decide
          simp [Rs.bytesOf, h1, add_assoc]
        have hs : sstep (none, at_ text pre, out) = .ok (.yield (none, at_ text (pre ++ ['"', '"']), out.push '"')) := by
          unfold sstep
          simp only [hb]
          rw [ite_eq_left (by exact hq), hi]
          rfl
        rw [List.forIn_cons, hs]
        obtain ⟨p, s, h⟩ := ih (pre ++ ['"', '"']) (by rw [ht]; simp) (out.push '"') l hl'
        refine ⟨p, s, ?_⟩
        simp only [bind, Except.bind]
        rw [h]
        simp [esc]
      · simp only [esc, ite_eq_right hc, List.cons_append] at ht
        have hb := bump_char pre (esc v ++ '"' :: rest) c
        rw [← ht] at hb
        have hs : sstep (none, at_ text pre, out) = .ok (.yield (none, at_ text (pre ++ [c]), out.push c)) := by
          unfold sstep
          simp only [hb]
          rfl
        rw [List.forIn_cons, hs]
        obtain ⟨p, s, h⟩ := ih (pre ++ [c]) (by rw [ht]; simp) (out.push c) l hl'
        refine ⟨p, s, ?_⟩
        simp only [bind, Except.bind]
        rw [h]
        simp [esc, hc]

/-- A quoted WKT string with its quotes doubled reads back as the name, and the parser stops right after the
closing quote. -/
theorem wkt_string_quoted (pre v rest : List Char) (hr : rest.head? ≠ some '"') (hl : v.length < Rs.loopFuel) :
    Gen.crs_text.WktParser.string (α := ℝ)
        (at_ (String.ofList (pre ++ '"' :: (esc v ++ '"' :: rest))) pre)
      = .ok (String.ofList v,
          at_ (String.ofList (pre ++ '"' :: (esc v ++ '"' :: rest))) (pre ++ '"' :: esc v ++ ['"'])) := by
  have hb := bump_char pre (esc v ++ '"' :: rest) '"'
  have hlen : v.length < (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)).length := by
    rw [List.length_range']; omega
  obtain ⟨p, s, h⟩ := string_run (String.ofList (pre ++ '"' :: (esc v ++ '"' :: rest))) rest hr v (pre ++ ['"'])
    (by simp) "" _ hlen
  unfold Gen.crs_text.WktParser.string
  simp only [hb, ne_eq, not_true_eq_false, ite_false, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  change ((forIn (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1))
      ((none, at_ (String.ofList (pre ++ '"' :: (esc v ++ '"' :: rest))) (pre ++ ['"']), "") : SState)
      (fun _ s => sstep s) : Except String SState) >>= _) = _
  rw [h]
  simp
  rfl

/-! ## The other steps of the parser -/

theorem head_at (pre rest : List Char) (T : String) (ht : T = String.ofList (pre ++ rest)) :
    Rs.getO (Rs.chars (Rs.sliceStr T (Rs.bytesOf pre) (Rs.slen T))) 0 = rest.head? := by
  subst ht
  rw [rest_from]
  cases rest <;> simp [Rs.getO, Rs.chars]

def Blank (c : Char) : Bool := Rs.isAsciiWs (Rs.cp c)

theorem skip_none (pre rest : List Char) (T : String) (ht : T = String.ofList (pre ++ rest))
    (hr : ∀ c, rest.head? = some c → Blank c = false) : WktParser.skip (α := ℝ) (at_ T pre) = at_ T pre := by
  have e : ((Option.map (fun ch => Rs.isAsciiWs (Rs.cp ch)) rest.head?).getD false) = false := by
    cases h : rest.head? with
    | none => rfl
    | some c => exact hr c h
  unfold WktParser.skip
  have r : Reach (m := Id) (fun s : WktParser =>
      if ¬ (((Option.map (fun (ch : Char) => Rs.isAsciiWs (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr s.text s.index (Rs.slen s.text))) 0)).getD false) = true)
        then pure (ForInStep.done s)
        else pure (ForInStep.yield ({ s with index := s.index + (1 : Int) } : WktParser))) 0 (at_ T pre) (at_ T pre) := by
    refine .done ?_
    rw [ite_eq_left]
    rw [show (at_ T pre).text = T from rfl, show (at_ T pre).index = (Rs.bytesOf pre : Int) from rfl, head_at pre rest T ht, e]
    simp
  exact congrArg Id.run (reach_loop r (by unfold Rs.loopFuel; omega))

theorem peek_at (pre rest : List Char) (T : String) (ht : T = String.ofList (pre ++ rest))
    (hr : ∀ c, rest.head? = some c → Blank c = false) : WktParser.peek (α := ℝ) (at_ T pre) = (rest.head?, at_ T pre) := by
  unfold WktParser.peek
  dsimp only
  rw [skip_none pre rest T ht hr]
  change (Rs.getO (Rs.chars (Rs.sliceStr T (Rs.bytesOf pre) (Rs.slen T))) 0, at_ T pre) = _
  rw [head_at pre rest T ht]

def Word (c : Char) : Bool := Rs.isAlnum (Rs.cp c) || decide (c = '_')

theorem alnum_range (n : Int) (h : Rs.isAlnum n = true) : 48 ≤ n ∧ n ≤ 122 := by
  unfold Rs.isAlnum Rs.isAlpha Rs.isUpper Rs.isLower Rs.isDigit at h
  simp at h
  omega

theorem word_small (c : Char) (h : Word c = true) : c.utf8Size = 1 := by
  have h2 : c.toNat ≤ 127 := by
    unfold Word at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have := (alnum_range _ h).2
      unfold Rs.cp at this
      omega
    · rw [of_decide_eq_true h]; decide
  exact Char.utf8Size_eq_one_iff.2 (by
    rw [UInt32.le_iff_toNat_le]; exact h2)

theorem word_not_blank (c : Char) (h : Word c = true) : Blank c = false := by
  unfold Word at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have := (alnum_range _ h).1
    unfold Blank Rs.isAsciiWs
    simp
    omega
  · rw [of_decide_eq_true h]; decide

def wordStep (s : WktParser) : Except String (ForInStep WktParser) :=
  if ¬ (((Option.map (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_'))) (Rs.getO (Rs.chars (Rs.sliceStr s.text s.index (Rs.slen s.text))) 0)).getD false) = true)
    then pure (ForInStep.done s)
    else pure (ForInStep.yield ({ s with index := s.index + (1 : Int) } : WktParser))

theorem word_run (w : List Char) : ∀ (pre rest : List Char) (T : String), T = String.ofList (pre ++ (w ++ rest)) →
    (∀ c ∈ w, Word c = true) → (∀ c, rest.head? = some c → Word c = false) →
      Reach wordStep w.length (at_ T pre) (at_ T (pre ++ w)) := by
  induction w with
  | nil =>
    intro pre rest T ht _ hr
    rw [List.append_nil]
    refine .done ?_
    unfold wordStep
    rw [ite_eq_left]
    rw [show (at_ T pre).text = T from rfl, show (at_ T pre).index = (Rs.bytesOf pre : Int) from rfl, head_at pre rest T ht]
    cases h : rest.head? with
    | none => simp
    | some c => have := hr c h; unfold Word at this; simp [this]
  | cons c w ih =>
    intro pre rest T ht hw hr
    have := ih (pre ++ [c]) rest T (by rw [ht]; simp) (fun d hd => hw d (by simp [hd])) hr
    rw [List.append_assoc, List.singleton_append] at this
    refine .next ?_ this
    unfold wordStep
    have hc := hw c (by simp)
    rw [ite_eq_right]
    · have e : (at_ T pre).index + 1 = (at_ T (pre ++ [c])).index := by
        change (Rs.bytesOf pre : Int) + 1 = (Rs.bytesOf (pre ++ [c]) : Int)
        simp [Rs.bytesOf, word_small c hc]
      rw [e]; rfl
    · rw [show (at_ T pre).text = T from rfl, show (at_ T pre).index = (Rs.bytesOf pre : Int) from rfl,
        head_at pre (c :: w ++ rest) T ht]
      unfold Word at hc
      simp [hc]

/-! ## The tree -/

def commas : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: y :: l => x ++ ',' :: commas (y :: l)

def itemText (f : Node ℝ → List Char) : Item ℝ → List Char
  | .String s => '"' :: (esc s.toList ++ ['"'])
  | .Node c => f c
  | .Number _ => []

/-- `KEYWORD[a,b,...]`, a text between quotes with its quotes doubled. -/
def written : ℕ → Node ℝ → List Char
  | 0, _ => []
  | n + 1, t => t.keyword.toList ++ '[' :: (commas (t.values.toList.map (itemText (written n))) ++ [']'])

/-- Names and nodes, no number, at most `n` levels, a name inside a node being one level more; keywords are ASCII letters, digits or `_`, a letter first. -/
def Good : ℕ → Node ℝ → Prop
  | 0, _ => False
  | n + 1, t => (∃ c r, t.keyword.toList = c :: r ∧ Rs.isAlpha (Rs.cp c) = true) ∧ (∀ c ∈ t.keyword.toList, Word c = true)
      ∧ t.keyword.length < Rs.loopFuel ∧ t.values.size < Rs.loopFuel
      ∧ ∀ i ∈ t.values.toList, match i with
        | .String s => 0 < n ∧ s.length < Rs.loopFuel
        | .Node c => Good n c
        | .Number _ => False

theorem peek_char (pre rest : List Char) (c : Char) (T : String) (ht : T = String.ofList (pre ++ c :: rest))
    (hc : Blank c = false) : WktParser.peek (α := ℝ) (at_ T pre) = (some c, at_ T pre) :=
  peek_at pre (c :: rest) T ht (fun d hd => by cases hd; exact hc)

theorem skip_char (pre rest : List Char) (c : Char) (T : String) (ht : T = String.ofList (pre ++ c :: rest))
    (hc : Blank c = false) : WktParser.skip (α := ℝ) (at_ T pre) = at_ T pre :=
  skip_none pre (c :: rest) T ht (fun d hd => by cases hd; exact hc)

noncomputable def listStep (f : WktParser → Except String (Item ℝ × WktParser)) (e : String) (s : WktParser × Array (Item ℝ)) :
    Except String (ForInStep (WktParser × Array (Item ℝ))) := do
  let x ← f s.1
  match (WktParser.peek (α := ℝ) (WktParser.skip (α := ℝ) x.2)).1 with
  | some ',' => pure (ForInStep.yield ((WktParser.bump (α := ℝ) (WktParser.peek (α := ℝ) (WktParser.skip (α := ℝ) x.2)).2).2, s.2.push x.1))
  | some ']' => pure (ForInStep.done ((WktParser.bump (α := ℝ) (WktParser.peek (α := ℝ) (WktParser.skip (α := ℝ) x.2)).2).2, s.2.push x.1))
  | _ => do
    throw e
    pure (ForInStep.yield ((WktParser.peek (α := ℝ) (WktParser.skip (α := ℝ) x.2)).2, s.2.push x.1))

theorem list_run (f : WktParser → Except String (Item ℝ × WktParser)) (e : String) (w : Item ℝ → List Char) (T : String)
    (rest : List Char) (l : List (Item ℝ)) : ∀ (i : Item ℝ) (acc : Array (Item ℝ)) (p : List Char),
    T = String.ofList (p ++ (commas ((i :: l).map w) ++ ']' :: rest)) →
    (∀ j ∈ i :: l, ∀ p q, T = String.ofList (p ++ (w j ++ q)) → q.head? ≠ some '"' → f (at_ T p) = .ok (j, at_ T (p ++ w j))) →
    Reach (listStep f e) l.length (at_ T p, acc) (at_ T (p ++ commas ((i :: l).map w) ++ [']']), acc ++ (i :: l).toArray) := by
  induction l with
  | nil =>
    intro i acc p ht hf
    have h1 := hf i (by simp) p (']' :: rest) (by rw [ht]; simp [commas]) (by simp)
    have h2 : T = String.ofList ((p ++ w i) ++ ']' :: rest) := by rw [ht]; simp [commas]
    have hb := bump_char (p ++ w i) rest ']'
    rw [← h2] at hb
    refine .done ?_
    unfold listStep
    dsimp only
    rw [h1]
    change (match (WktParser.peek (α := ℝ) (WktParser.skip (α := ℝ) (at_ T (p ++ w i)))).1 with | some ',' => _ | some ']' => _ | _ => _) = _
    rw [skip_char _ _ ']' T h2 (by decide), peek_char _ _ ']' T h2 (by decide)]
    dsimp only
    rw [hb]
    simp [commas]
  | cons j l ih =>
    intro i acc p ht hf
    have hc : commas ((i :: j :: l).map w) = w i ++ ',' :: commas ((j :: l).map w) := by simp [commas]
    rw [hc] at ht
    have h1 := hf i (by simp) p (',' :: (commas ((j :: l).map w) ++ ']' :: rest)) (by rw [ht]; simp) (by simp)
    have h2 : T = String.ofList ((p ++ w i) ++ ',' :: (commas ((j :: l).map w) ++ ']' :: rest)) := by rw [ht]; simp
    have hb := bump_char (p ++ w i) (commas ((j :: l).map w) ++ ']' :: rest) ','
    rw [← h2] at hb
    have := ih j (acc.push i) (p ++ w i ++ [',']) (by rw [ht]; simp) (fun k hk => hf k (by simp [List.mem_cons.1 hk]))
    rw [hc]
    refine .next (u := (at_ T (p ++ w i ++ [',']), acc.push i)) ?_ (by simpa using this)
    unfold listStep
    dsimp only
    rw [h1]
    change (match (WktParser.peek (α := ℝ) (WktParser.skip (α := ℝ) (at_ T (p ++ w i)))).1 with | some ',' => _ | some ']' => _ | _ => _) = _
    rw [skip_char _ _ ',' T h2 (by decide), peek_char _ _ ',' T h2 (by decide)]
    dsimp only
    rw [hb]
    rfl

theorem read_node (n : ℕ) : ∀ m, 2 * n ≤ m → ∀ (t : Node ℝ) (pre rest : List Char) (T : String) (lv : Int),
    lv + n ≤ 16 → Good n t → T = String.ofList (pre ++ (written n t ++ rest)) →
    (WktParser.item.deep (α := ℝ) m ()).crs_text_WktParser_node (at_ T pre) lv = .ok (t, at_ T (pre ++ written n t)) := by
  induction n with
  | zero => intro _ _ t _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro m hm t pre rest T lv hlvn hg ht
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨⟨c, r, hk, ha⟩, hw, hl, hv, hi⟩ := hg
    have item : ∀ i ∈ t.values.toList, ∀ (p q : List Char), T = String.ofList (p ++ (itemText (written n) i ++ q)) →
        q.head? ≠ some '"' → (WktParser.item.deep (α := ℝ) (m + 1) ()).crs_text_WktParser_item (at_ T p) (lv + 1)
          = .ok (i, at_ T (p ++ itemText (written n) i)) := by
      intro i him p q hT hq
      have hgi := hi i him
      have hlv : lv + 1 ≠ (MAX_WKT_LEVELS (α := ℝ) : Int) := by
        have hn : 0 < n := by
          cases i with
          | Number x => exact hgi.elim
          | String s => exact hgi.1
          | Node t => cases n with
            | zero => exact hgi.elim
            | succ k => omega
        change lv + 1 ≠ 16
        push_cast at hlvn
        omega
      change WktParser.item.once (α := ℝ) (WktParser.item.deep (α := ℝ) m) (at_ T p) (lv + 1) = _
      unfold WktParser.item.once
      rw [ite_eq_right hlv]
      cases i with
      | Number x => exact hgi.elim
      | String s =>
        have hT : T = String.ofList (p ++ '"' :: (esc s.toList ++ '"' :: q)) := by rw [hT]; simp [itemText]
        have := wkt_string_quoted p s.toList q hq (by simpa [String.length_toList] using hgi.2)
        rw [← hT] at this
        dsimp only
        rw [peek_char p _ '"' T hT (by decide)]
        dsimp only
        rw [this]
        simp [itemText]
      | Node t =>
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := by
          cases n with
          | zero => exact hgi.elim
          | succ k => exact ⟨k, rfl⟩
        have hr := ih m (by omega) t p q T (lv + 1) (by push_cast at hlvn ⊢; omega) hgi hT
        obtain ⟨⟨c, r, hk, ha⟩, hw, -⟩ := hgi
        have hT2 : T = String.ofList (p ++ c :: (r ++ '[' :: (commas (t.values.toList.map (itemText (written n))) ++ [']']) ++ q)) := by
          rw [hT]; simp [itemText, written, hk]
        have hq2 : c ≠ '"' := by rintro rfl; revert ha; decide
        dsimp only
        rw [peek_char p _ c T hT2 (word_not_blank c (hw c (by simp [hk])))]
        dsimp only
        split
        · rename_i h; cases h; exact (hq2 rfl).elim
        · rename_i ch _ h
          cases h
          rw [ite_eq_left ha, hr]
          rfl
        · rename_i _ h; exact (h _ rfl).elim
    have h1 : T = String.ofList (pre ++ (t.keyword.toList ++ ('[' :: (commas (t.values.toList.map (itemText (written n))) ++ ']' :: rest)))) := by
      rw [ht]; simp [written]
    have h1' : T = String.ofList (pre ++ c :: (r ++ ('[' :: (commas (t.values.toList.map (itemText (written n))) ++ ']' :: rest)))) := by
      rw [h1, hk]; simp
    have h2 : T = String.ofList ((pre ++ t.keyword.toList) ++ '[' :: (commas (t.values.toList.map (itemText (written n))) ++ ']' :: rest)) := by
      rw [h1]; simp
    have h3 : T = String.ofList ((pre ++ t.keyword.toList ++ ['[']) ++ (commas (t.values.toList.map (itemText (written n))) ++ ']' :: rest)) := by
      rw [h1]; simp
    change WktParser.node.once (α := ℝ) (WktParser.item.deep (α := ℝ) (m + 1)) (at_ T pre) lv = _
    unfold WktParser.node.once
    dsimp only
    rw [skip_char pre _ c T h1' (word_not_blank c (hw c (by simp [hk])))]
    have hkw := reach_loop (word_run t.keyword.toList pre _ T h1 hw (by intro d hd; cases hd; decide))
      (by simpa [String.length_toList] using hl)
    unfold wordStep at hkw
    rw [hkw, pure_bind]
    have hb2 : WktParser.bump (α := ℝ) (at_ T (pre ++ t.keyword.toList))
        = (some '[', at_ T (pre ++ t.keyword.toList ++ ['['])) := by
      have := bump_char (pre ++ t.keyword.toList) (commas (t.values.toList.map (itemText (written n))) ++ ']' :: rest) '['
      rwa [← h2] at this
    have hkey : Rs.sliceStr T (at_ T pre).index (at_ T (pre ++ t.keyword.toList)).index = t.keyword := by
      have := sliceStr_mid pre t.keyword.toList ('[' :: (commas (t.values.toList.map (itemText (written n))) ++ ']' :: rest))
      rw [← h2, String.ofList_toList] at this
      refine Eq.trans ?_ this
      congr 1
      unfold at_ Rs.bytesOf
      rw [List.map_append, List.sum_append]
      push_cast
      rfl
    have hidx : (at_ T (pre ++ t.keyword.toList)).index ≠ (at_ T pre).index := by
      change (Rs.bytesOf _ : Int) ≠ (Rs.bytesOf _ : Int)
      have := c.utf8Size_pos
      simp only [Rs.bytesOf, hk, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
    rw [ite_eq_right hidx, skip_char _ _ '[' T h2 (by decide), peek_char _ _ '[' T h2 (by decide)]
    dsimp only
    rw [hb2]
    dsimp only
    rw [ite_eq_right (by simp)]
    rw [show (at_ T (pre ++ t.keyword.toList)).text = T from rfl, hkey]
    cases hvs : t.values.toList with
    | nil =>
      have h4 : T = String.ofList ((pre ++ t.keyword.toList ++ ['[']) ++ ']' :: rest) := by rw [h3, hvs]; simp [commas]
      have hb := bump_char (pre ++ t.keyword.toList ++ ['[']) rest ']'
      rw [← h4] at hb
      rw [skip_char _ _ ']' T h4 (by decide), peek_char _ _ ']' T h4 (by decide), ite_eq_left rfl, hb]
      have : t = { keyword := t.keyword, values := #[] } := by
        obtain ⟨k, v⟩ := t
        change v.toList = [] at hvs
        rw [Array.toList_eq_nil_iff.1 hvs]
      simp only [written, hvs]
      rw [← this]
      simp [commas]
      rfl
    | cons i l =>
      obtain ⟨d, q, hd, hd1, hd2⟩ : ∃ d q, T = String.ofList ((pre ++ t.keyword.toList ++ ['[']) ++ d :: q)
          ∧ Blank d = false ∧ d ≠ ']' := by
        have hh : ∃ d q, itemText (written n) i = d :: q ∧ Blank d = false ∧ d ≠ ']' := by
          have hgi := hi i (by rw [hvs]; simp)
          cases i with
          | Number x => exact hgi.elim
          | String s => exact ⟨'"', _, rfl, by decide, by decide⟩
          | Node u =>
            cases n with
            | zero => exact hgi.elim
            | succ n =>
              obtain ⟨⟨c, r, hk, ha⟩, hw, -⟩ := hgi
              refine ⟨c, r ++ '[' :: (commas (u.values.toList.map (itemText (written n))) ++ [']']), by simp [itemText, written, hk],
                word_not_blank c (hw c (by simp [hk])), ?_⟩
              rintro rfl; revert ha; decide
        obtain ⟨d, q, h5, h6⟩ := hh
        obtain ⟨q', h7⟩ : ∃ q', commas ((i :: l).map (itemText (written n))) = d :: q' := by
          cases l with
          | nil => exact ⟨q, by simp [commas, h5]⟩
          | cons y l => exact ⟨q ++ ',' :: commas ((y :: l).map (itemText (written n))), by simp [commas, h5]⟩
        refine ⟨d, q' ++ ']' :: rest, ?_, h6⟩
        rw [h3, hvs, h7]; rfl
      have hrun := list_run (fun s => (WktParser.item.deep (α := ℝ) (m + 1) ()).crs_text_WktParser_item s (lv + 1))
        ("WKT keyword " ++ t.keyword ++ " is not closed") (itemText (written n)) T rest l i #[] (pre ++ t.keyword.toList ++ ['['])
        (by rw [h3, hvs]) (fun j hj => item j (by rw [hvs]; exact hj))
      have hloop := reach_loop hrun (by
        have : t.values.size = l.length + 1 := by rw [← Array.length_toList, hvs]; rfl
        omega)
      unfold listStep at hloop
      dsimp only at hloop
      rw [skip_char _ _ d T hd hd1, peek_char _ _ d T hd hd1]
      refine (ite_eq_right (show ¬ (some d = some ']') by simpa using hd2)).trans ?_
      refine (congrArg (fun z => z >>= _) hloop).trans ?_
      have : t = { keyword := t.keyword, values := #[] ++ (i :: l).toArray } := by
        obtain ⟨k, v⟩ := t
        change v.toList = _ at hvs
        rw [← hvs]; simp
      simp only [written, hvs]
      change Except.ok (_, _) = Except.ok (_, _)
      rw [← this]
      simp

/-- A tree of names and nodes written as WKT, each quote inside a name doubled, is read back as the same tree by
`parse_wkt`: no node, no name and no order is lost. The tree has at most 16 levels, a name inside a node being one level
more, which is all that the reader accepts. -/
theorem tx_wkt_written_reads_back (n : ℕ) (hn : n ≤ 16) (t : Node ℝ) (h : Good n t) :
    parse_wkt (α := ℝ) (String.ofList (written n t)) = .ok t := by
  have hT : String.ofList (written n t) = String.ofList ([] ++ (written n t ++ [])) := by simp
  have h1 := read_node n (Rs.loopFuel + 1) (by unfold Rs.loopFuel; omega) t [] [] _ 0 (by omega) h hT
  rw [List.nil_append] at h1
  have h2 := skip_none (written n t) [] (String.ofList (written n t)) (by simp) (by simp)
  unfold parse_wkt
  dsimp only
  change ((WktParser.item.deep (α := ℝ) (Rs.loopFuel + 1) ()).crs_text_WktParser_node (at_ (String.ofList (written n t)) []) 0
    >>= _) = _
  rw [h1]
  change (if (WktParser.skip (α := ℝ) (at_ (String.ofList (written n t)) (written n t))).index
    ≠ Rs.slen (WktParser.skip (α := ℝ) (at_ (String.ofList (written n t)) (written n t))).text then _ else _) = _
  rw [h2, ite_eq_right]
  · rfl
  · rw [not_not]
    exact (slen_ofList _).symm

/-- The hypotheses hold for a real definition. -/
example : Good 3 { keyword := "GEOGCS", values := #[.String "a \"b\"", .Node { keyword := "DATUM", values := #[.String "d"] }] } := by
  refine ⟨⟨'G', _, rfl, by decide⟩, by (simp; decide), by simp [Rs.loopFuel, String.length], by simp [Rs.loopFuel], ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨by decide, by decide⟩
  · refine ⟨⟨'D', _, rfl, by decide⟩, by (simp; decide), by simp [Rs.loopFuel, String.length], by simp [Rs.loopFuel], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    decide

/-- `A[A[...A["x"]...]]`, `n + 1` levels. -/
def nest : ℕ → Node ℝ
  | 0 => { keyword := "A", values := #[.String "x"] }
  | n + 1 => { keyword := "A", values := #[.Node (nest n)] }

theorem small_a : "A".length < Rs.loopFuel := by
  rw [show "A".length = 1 from rfl]; unfold Rs.loopFuel; omega

theorem small_x : "x".length < Rs.loopFuel := by
  rw [show "x".length = 1 from rfl]; unfold Rs.loopFuel; omega

theorem nest_good (n : ℕ) : Good (n + 2) (nest n) := by
  have key : ∀ (m : ℕ) (i : Item ℝ), (match i with
      | .String s => 0 < m ∧ s.length < Rs.loopFuel
      | .Node c => Good m c
      | .Number _ => False) → Good (m + 1) { keyword := "A", values := #[i] } := by
    intro m i h
    refine ⟨⟨'A', [], by simp, by decide⟩, by (simp; decide), small_a, ?_, ?_⟩
    · change 1 < Rs.loopFuel
      unfold Rs.loopFuel; omega
    · intro k hk
      have : k = i := by simpa using hk
      rw [this]; exact h
  induction n with
  | zero => exact key 1 _ ⟨by decide, small_x⟩
  | succ n ih => exact key (n + 2) _ ih

/-- The nested text `A[A[...A["x"]...]]` is read up to 15 brackets. -/
theorem tx_wkt_nested_read (n : ℕ) (hn : n + 1 ≤ 15) :
    parse_wkt (α := ℝ) (String.ofList (written (n + 2) (nest n))) = .ok (nest n) :=
  tx_wkt_written_reads_back (n + 2) (by omega) _ (nest_good n)

/-- `item` never reads anything at the level 16. -/
theorem tx_wkt_item_last_level (s : WktParser) :
    WktParser.item (α := ℝ) s 16 = .error "WKT has too many nesting levels" := by
  unfold WktParser.item WktParser.item.once
  dsimp only
  rw [ite_eq_left (show (16 : Int) = MAX_WKT_LEVELS (α := ℝ) from rfl)]; rfl

/-- `A[` written `k` times. -/
def opens : ℕ → List Char
  | 0 => []
  | k + 1 => 'A' :: '[' :: opens k

theorem forIn_error {σ : Type} (f : ℕ → σ → Except String (ForInStep σ)) (s : σ) (e : String) (h : ∀ k, f k s = .error e) :
    forIn [0:Rs.loopFuel] s f = .error e := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have : ∃ a l, List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1 = a :: l := by
    have h : Std.Legacy.Range.size [0:Rs.loopFuel] = 999999 + 1 := by simp [Std.Legacy.Range.size, Rs.loopFuel]
    rw [h, List.range'_succ]; exact ⟨_, _, rfl⟩
  obtain ⟨a, l, hl⟩ := this
  change forIn (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1) s f = _
  rw [hl, List.forIn_cons, h]; rfl

theorem node_refused (m : ℕ) (e : String) (pre q : List Char) (d : Char) (T : String) (lv : Int)
    (ht : T = String.ofList (pre ++ 'A' :: '[' :: d :: q)) (hd : Blank d = false) (hd2 : d ≠ ']')
    (h : (WktParser.item.deep (α := ℝ) m ()).crs_text_WktParser_item (at_ T (pre ++ ['A', '['])) (lv + 1) = .error e) :
    WktParser.node.once (α := ℝ) (WktParser.item.deep (α := ℝ) m) (at_ T pre) lv = .error e := by
  have h1 : T = String.ofList (pre ++ (['A'] ++ '[' :: d :: q)) := ht
  have h2 : T = String.ofList ((pre ++ ['A']) ++ '[' :: d :: q) := by rw [ht]; simp
  have h3 : T = String.ofList ((pre ++ ['A', '[']) ++ d :: q) := by rw [ht]; simp
  unfold WktParser.node.once
  dsimp only
  rw [skip_char pre _ 'A' T ht (by decide)]
  have hkw := reach_loop (word_run ['A'] pre _ T h1 (by intro c hc; rw [List.mem_singleton.1 hc]; decide)
    (by intro d hd; cases hd; decide)) (by change 1 < Rs.loopFuel; unfold Rs.loopFuel; omega)
  unfold wordStep at hkw
  rw [hkw, pure_bind]
  have hb2 : WktParser.bump (α := ℝ) (at_ T (pre ++ ['A'])) = (some '[', at_ T (pre ++ ['A', '['])) := by
    have := bump_char (pre ++ ['A']) (d :: q) '['
    rw [← h2] at this
    simpa using this
  have hidx : (at_ T (pre ++ ['A'])).index ≠ (at_ T pre).index := by
    change (Rs.bytesOf _ : Int) ≠ (Rs.bytesOf _ : Int)
    have := Char.utf8Size_pos 'A'
    simp only [Rs.bytesOf, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  rw [ite_eq_right hidx, skip_char _ _ '[' T h2 (by decide), peek_char _ _ '[' T h2 (by decide)]
  dsimp only
  rw [hb2]
  dsimp only
  rw [ite_eq_right (by simp), skip_char _ _ d T h3 hd, peek_char _ _ d T h3 hd]
  refine (ite_eq_right (show ¬ (some d = some ']') by simpa using hd2)).trans ?_
  refine (congrArg (fun z => z >>= _) (forIn_error _ _ e ?_)).trans rfl
  intro k
  dsimp only
  rw [h]; rfl

theorem opens_refused (k : ℕ) : ∀ (m : ℕ), 2 * k ≤ m → ∀ (pre q : List Char) (d : Char) (T : String),
    T = String.ofList (pre ++ (opens k ++ d :: q)) → Blank d = false → d ≠ ']' →
    (WktParser.item.deep (α := ℝ) (m + 1) ()).crs_text_WktParser_item (at_ T pre) (16 - k)
      = .error "WKT has too many nesting levels" := by
  induction k with
  | zero =>
    intro m _ pre q d T _ _ _
    change WktParser.item.once (α := ℝ) (WktParser.item.deep (α := ℝ) m) (at_ T pre) (16 - ((0 : ℕ) : Int)) = _
    unfold WktParser.item.once
    rw [ite_eq_left (by simp; rfl)]; rfl
  | succ k ih =>
    intro m hm pre q d T ht hd hd2
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have hc : ∃ d' q', opens k ++ d :: q = d' :: q' ∧ Blank d' = false ∧ d' ≠ ']' := by
      cases k with
      | zero => exact ⟨d, q, rfl, hd, hd2⟩
      | succ k => exact ⟨'A', _, rfl, by decide, by decide⟩
    obtain ⟨d', q', hq, h1, h2⟩ := hc
    have ht2 : T = String.ofList (pre ++ 'A' :: '[' :: d' :: q') := by rw [ht, ← hq]; rfl
    have h3 := ih m (by omega) (pre ++ ['A', '[']) q d T (by rw [ht]; simp [opens]) hd hd2
    have h4 := node_refused (m + 1) _ pre q' d' T (16 - ((k + 1 : ℕ) : Int)) ht2 h1 h2
      (by rw [show (16 - ((k + 1 : ℕ) : Int)) + 1 = 16 - (k : Int) by push_cast; ring]; exact h3)
    change WktParser.item.once (α := ℝ) (WktParser.item.deep (α := ℝ) (m + 2)) (at_ T pre) (16 - ((k + 1 : ℕ) : Int)) = _
    unfold WktParser.item.once
    rw [ite_eq_right (by change ¬ (16 - ((k + 1 : ℕ) : Int) = 16); push_cast; omega)]
    dsimp only
    rw [peek_char pre _ 'A' T ht2 (by decide)]
    dsimp only
    split
    · rename_i h; cases h
    · rename_i ch _ h
      cases h
      rw [ite_eq_left (by decide)]
      refine (congrArg (fun z => z >>= _) h4).trans rfl
    · rename_i _ h; exact (h _ rfl).elim

/-- A text that starts with sixteen `A[` and then anything but a blank or `]` is refused for its nesting, whatever
follows: the parser goes no deeper. -/
theorem tx_wkt_too_deep_refused (d : Char) (q : List Char) (hd : Blank d = false) (hd2 : d ≠ ']') :
    parse_wkt (α := ℝ) (String.ofList (opens 16 ++ d :: q)) = .error "WKT has too many nesting levels" := by
  have ht : String.ofList (opens 16 ++ d :: q) = String.ofList ([] ++ 'A' :: '[' :: 'A' :: ('[' :: (opens 14 ++ d :: q))) := rfl
  obtain ⟨m, hm, hm2⟩ : ∃ m, Rs.loopFuel = m + 1 ∧ 2 * 15 ≤ m := ⟨999999, rfl, by omega⟩
  have h := opens_refused 15 m hm2 ['A', '['] q d _ (show String.ofList (opens 16 ++ d :: q)
    = String.ofList (['A', '['] ++ (opens 15 ++ d :: q)) from rfl) hd hd2
  have h2 := node_refused (m + 1) _ [] _ 'A' _ 0 ht (by decide) (by decide) h
  rw [← hm] at h2
  unfold parse_wkt WktParser.node
  dsimp only
  refine (congrArg (fun z => z >>= _) h2).trans rfl

theorem written_nest (n : ℕ) : ∀ k, k ≤ n + 1 → ∃ d q, written (n + 2) (nest n) = opens k ++ d :: q ∧ Blank d = false ∧ d ≠ ']' := by
  induction n with
  | zero =>
    intro k hk
    have e : written 2 (nest 0) = 'A' :: '[' :: '"' :: ['x', '"', ']'] := by
      simp [written, nest, itemText, commas, esc]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact ⟨_, _, e, by decide, by decide⟩
    · exact ⟨_, _, e, by decide, by decide⟩
  | succ n ih =>
    intro k hk
    have e : written (n + 3) (nest (n + 1)) = 'A' :: '[' :: (written (n + 2) (nest n) ++ [']']) := by
      rw [written, nest]; simp [itemText, commas]
    cases k with
    | zero => exact ⟨_, _, e, by decide, by decide⟩
    | succ k =>
      obtain ⟨d, q, h, h1, h2⟩ := ih k (by omega)
      exact ⟨d, q ++ [']'], by rw [e, h]; simp [opens], h1, h2⟩

/-- The nested text `A[A[...A["x"]...]]` is read exactly up to 15 brackets: from the 16th on, it is refused. -/
theorem tx_wkt_nested_refused (n : ℕ) (hn : 16 ≤ n + 1) :
    parse_wkt (α := ℝ) (String.ofList (written (n + 2) (nest n))) = .error "WKT has too many nesting levels" := by
  obtain ⟨d, q, h, h1, h2⟩ := written_nest n 16 hn
  rw [h]; exact tx_wkt_too_deep_refused d q h1 h2

end ProjModel.TxWktText
