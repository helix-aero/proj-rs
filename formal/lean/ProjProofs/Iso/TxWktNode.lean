import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt_import.s01

/-! # A WKT tree written, then read, is the same tree -/

namespace ProjModel.TxWktNode

open ProjModel Gen.iso19111.wkt_import Gen.iso19111.model

/-! ## Loops -/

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

/-! ## Places in a text -/

/-- Byte `i` of `text` is a character boundary, and `rest` is what follows. -/
def At (text : String) (i : Int) (rest : List Char) : Prop :=
  ∃ pre, text.toList = pre ++ rest ∧ i = (Rs.bytesOf pre : Int)

theorem bytesOf_append (a b : List Char) : Rs.bytesOf (a ++ b) = Rs.bytesOf a + Rs.bytesOf b := by
  simp [Rs.bytesOf]

theorem bytesOf_cons (c : Char) (b : List Char) : Rs.bytesOf (c :: b) = c.utf8Size + Rs.bytesOf b := by
  simp [Rs.bytesOf]

theorem slen_toList (s : String) : Rs.slen s = (Rs.bytesOf s.toList : Int) := by
  have key : ∀ l : List Char, (String.ofList l).utf8ByteSize = Rs.bytesOf l := by
    intro l
    induction l with
    | nil => rfl
    | cons c r ih =>
      rw [show String.ofList (c :: r) = String.singleton c ++ String.ofList r by
        rw [show c :: r = [c] ++ r from rfl, String.ofList_append, ← String.singleton_eq_ofList]]
      rw [String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton, bytesOf_cons]
  have := key s.toList
  rw [String.ofList_toList] at this
  unfold Rs.slen; exact_mod_cast this

theorem takeBytes_append (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [bytesOf_cons, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem at_start (text : String) : At text 0 text.toList := ⟨[], rfl, rfl⟩

theorem at_len {text : String} {i : Int} {rest : List Char} (h : At text i rest) :
    i + (Rs.bytesOf rest : Int) = Rs.slen text := by
  obtain ⟨pre, h, rfl⟩ := h
  rw [slen_toList, h, bytesOf_append]; push_cast; ring

theorem at_nonneg {text : String} {i : Int} {rest : List Char} (h : At text i rest) : 0 ≤ i := by
  obtain ⟨pre, _, rfl⟩ := h; positivity

theorem bytesOf_pos {l : List Char} (h : l ≠ []) : 0 < Rs.bytesOf l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons c r => rw [bytesOf_cons]; have := c.utf8Size_pos; omega

theorem at_end_iff {text : String} {i : Int} {rest : List Char} (h : At text i rest) :
    i = Rs.slen text ↔ rest = [] := by
  have := at_len h
  constructor
  · intro e; by_contra hr; have := bytesOf_pos hr; omega
  · rintro rfl; simp [Rs.bytesOf] at this; omega

theorem at_lt_iff {text : String} {i : Int} {rest : List Char} (h : At text i rest) :
    i < Rs.slen text ↔ rest ≠ [] := by
  have := at_len h
  have := at_end_iff h
  constructor
  · intro l e; have := this.2 e; omega
  · intro hr; have := bytesOf_pos hr; omega

theorem at_append {text : String} {i : Int} {a rest : List Char} (h : At text i (a ++ rest)) :
    At text (i + (Rs.bytesOf a : Int)) rest := by
  obtain ⟨pre, h, rfl⟩ := h
  exact ⟨pre ++ a, by rw [h, List.append_assoc], by rw [bytesOf_append]; push_cast; ring⟩

theorem at_next {text : String} {i : Int} {c : Char} {rest : List Char} (h : At text i (c :: rest)) :
    At text (i + (c.utf8Size : Int)) rest := by
  have := at_append (a := [c]) h
  simpa [Rs.bytesOf] using this

theorem at_next_ascii {text : String} {i : Int} {c : Char} {rest : List Char} (h : At text i (c :: rest))
    (hc : c.utf8Size = 1) : At text (i + 1) rest := by
  have := at_next h; rwa [hc] at this

theorem at_slice {text : String} {i : Int} {rest : List Char} (h : At text i rest) :
    Rs.sliceStr text i (Rs.slen text) = String.ofList rest := by
  obtain ⟨pre, h, rfl⟩ := h
  unfold Rs.sliceStr Rs.getStr
  rw [slen_toList, h, ite_eq_right (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, bytesOf_append]; push_cast; omega)]
  have h2 := takeBytes_append (pre ++ rest) []
  rw [List.append_nil] at h2
  rw [Int.toNat_natCast, Int.toNat_natCast, h2, takeBytes_append]
  simp

theorem at_char {text : String} {i : Int} {rest : List Char} (h : At text i rest) :
    Rs.getO (Rs.chars (Rs.sliceStr text i (Rs.slen text))) 0 = rest.head? := by
  rw [at_slice h]; cases rest <;> simp [Rs.getO, Rs.chars]

theorem startsWith_char (l : List Char) (c : Char) :
    Rs.startsWith (String.ofList l) (Rs.pChar c) = decide (l.head? = some c) := by
  unfold Rs.startsWith
  rw [String.toList_ofList]
  cases l with
  | nil => simp [Rs.pChar, Rs.pFn]
  | cons d r => by_cases h : d = c <;> simp [Rs.pChar, Rs.pFn, h]

/-! ## Blanks -/

def Blank (c : Char) : Prop := Rs.isAsciiWs (Rs.cp c) = true

/-- `l` does not start with a blank. -/
def Solid (l : List Char) : Prop := ∀ c, l.head? = some c → ¬ Blank c

noncomputable def spaceStep (text : String) (s : Int) : Id (ForInStep Int) :=
  if ¬ (((Option.map (fun (ch : Char) => Rs.isAsciiWs (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr text s (Rs.slen text))) 0)).getD false) = true)
  then pure (.done s) else pure (.yield (s + 1))

theorem skip_eq (text : String) (i : Int) :
    skip_space (α := ℝ) text i = Id.run (forIn [0:Rs.loopFuel] i (fun _ s => spaceStep text s)) := rfl

theorem blank_size {c : Char} (h : Blank c) : c.utf8Size = 1 := by
  have h2 : c.toNat ≤ 127 := by
    simp only [Blank, Rs.isAsciiWs, Rs.cp, Bool.or_eq_true, beq_iff_eq] at h; omega
  have : c.val ≤ 127 := by
    rw [UInt32.le_iff_toNat_le]; exact h2
  exact Char.utf8Size_eq_one_iff.2 this

theorem skip_blanks {text : String} (w rest : List Char) {i : Int} (h : At text i (w ++ rest)) (hw : ∀ c ∈ w, Blank c)
    (hl : w.length < Rs.loopFuel) (hr : Solid rest) : At text (skip_space (α := ℝ) text i) rest := by
  have key : ∀ (w : List Char) (i : Int), At text i (w ++ rest) → (∀ c ∈ w, Blank c) →
      ∃ j, Reach (spaceStep text) w.length i j ∧ At text j rest := by
    intro w
    induction w with
    | nil =>
      intro i h _
      refine ⟨i, .done ?_, h⟩
      unfold spaceStep
      rw [at_char h, ite_eq_left]
      cases hh : ([] ++ rest : List Char).head? with
      | none => simp
      | some c => simpa [Blank] using hr c (by simpa using hh)
    | cons c w ih =>
      intro i h hw
      have hc := hw c (by simp)
      obtain ⟨j, hj, hat⟩ := ih (i + 1) (at_next_ascii h (blank_size hc)) (fun d hd => hw d (by simp [hd]))
      refine ⟨j, .next ?_ hj, hat⟩
      unfold spaceStep
      rw [at_char h, ite_eq_right]
      simpa [Blank] using hc
  obtain ⟨j, hj, hat⟩ := key w i h hw
  rw [skip_eq, reach_loop hj hl]
  exact hat

theorem skip_none {text : String} {rest : List Char} {i : Int} (h : At text i rest) (hr : Solid rest) :
    skip_space (α := ℝ) text i = i := by
  have : Reach (spaceStep text) 0 i i := by
    refine .done ?_
    unfold spaceStep
    rw [at_char h, ite_eq_left]
    cases hh : rest.head? with
    | none => simp
    | some c => simpa [Blank] using hr c hh
  rw [skip_eq, reach_loop this (by unfold Rs.loopFuel; norm_num)]
  rfl

/-! ## The first token of a node -/

abbrev Tok := Int × String × Bool × Bool

noncomputable def tokStep (text : String) (s : Tok) : Except FactoryError (ForInStep Tok) :=
  if ¬ (s.1 < Rs.slen text) then pure (.done s) else
  let rest := Rs.sliceStr text s.1 (Rs.slen text)
  let ch : Char := (Rs.getO (Rs.chars rest) 0).getD default
  if (¬ (s.2.2.1 = true)) ∧ (((decide ((ch = '[') ∨ (ch = '(') ∨ (ch = ',') ∨ (ch = ']') ∨ (ch = ')'))) = true) ∨ ((Rs.isAsciiWs (Rs.cp ch)) = true)) then
    pure (.done s)
  else if ch = '"' then
    if ¬ (s.2.2.1 = true) then pure (.yield (s.1 + 1, s.2.1.push '"', true, false))
    else if ¬ (s.2.2.2 = true) then
      if (Rs.startsWith (Rs.sliceStr rest (1 : Int) (Rs.slen rest)) (Rs.pChar '"')) = true then
        pure (.yield (s.1 + 2, s.2.1.push '"', s.2.2.1, s.2.2.2))
      else pure (.yield (s.1 + 1, s.2.1.push '"', false, s.2.2.2))
    else pure (.yield (s.1 + 1, s.2.1.push '"', s.2.2.1, s.2.2.2))
  else if (¬ (s.2.2.1 = true)) ∧ ((Rs.startsWith rest (Rs.pChar '“')) = true) then
    pure (.yield (s.1 + Int.ofNat '“'.utf8Size, s.2.1.push '"', true, true))
  else if ((s.2.2.1 = true) ∧ (s.2.2.2 = true)) ∧ ((Rs.startsWith rest (Rs.pChar '”')) = true) then
    pure (.yield (s.1 + Int.ofNat '”'.utf8Size, s.2.1.push '"', false, false))
  else pure (.yield (s.1 + Int.ofNat ch.utf8Size, s.2.1.push ch, s.2.2.1, s.2.2.2))

abbrev Kids := Int × WktNode

noncomputable def kidStep (r : String → Int → Int → Except FactoryError (WktNode × Int)) (text : String) (level : Int)
    (s : Kids) : Except FactoryError (ForInStep Kids) :=
  if ¬ (s.1 < Rs.slen text) then pure (.done s) else
  let closer : Char := (Rs.getO (Rs.chars (Rs.sliceStr text s.1 (Rs.slen text))) 0).getD default
  if (closer = ']') ∨ (closer = ')') then pure (.done s) else
  r text s.1 (level + 1) >>= fun x =>
  if x.2 ≤ s.1 then throw (invalid (α := ℝ) "missing ]") else
  let index := skip_space (α := ℝ) text x.2
  let node : WktNode := { s.2 with children := s.2.children.push x.1 }
  if (index < Rs.slen text) ∧ ((Rs.startsWith (Rs.sliceStr text index (Rs.slen text)) (Rs.pChar ',')) = true) then
    pure (.yield (skip_space (α := ℝ) text (index + 1), node))
  else pure (.yield (index, node))

noncomputable def body (r : String → Int → Int → Except FactoryError (WktNode × Int)) (text : String) (level : Int)
    (index : Int) (value : String) : Except FactoryError (WktNode × Int) :=
  forIn [0:Rs.loopFuel] ((skip_space (α := ℝ) text (index + 1), ⟨value, #[]⟩) : Kids) (fun _ s => kidStep r text level s)
    >>= fun s =>
  if (s.1 = Rs.slen text) ∨ (¬ ((match Rs.getO (Rs.chars (Rs.sliceStr text s.1 (Rs.slen text))) 0 with | some ']' | some ')' => true | _ => false) = true)) then
    throw (invalid (α := ℝ) "missing ]")
  else pure (s.2, s.1 + 1)

noncomputable def rest (r : String → Int → Int → Except FactoryError (WktNode × Int)) (text : String) (start level : Int)
    (s : Tok) : Except FactoryError (WktNode × Int) :=
  let index := skip_space (α := ℝ) text s.1
  if index = Rs.slen text then throw (invalid (α := ℝ) (if start = (0 : Int) then "missing [" else "missing , or ]")) else
  let ch : Char := (Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0).getD default
  if start > 0 ∧ ch = ',' then pure (⟨s.2.1, #[]⟩, index + 1) else
  if start > 0 ∧ (ch = ']' ∨ ch = ')') then pure (⟨s.2.1, #[]⟩, index) else
  if (ch ≠ '[') ∧ (ch ≠ '(') then throw (invalid (α := ℝ) "missing [") else
  body r text level index s.2.1

theorem bind_same {ε σ τ : Type} {x y : Except ε σ} {f g : σ → Except ε τ} (h : x = y) (hf : ∀ s, f s = g s) :
    x >>= f = y >>= g := by
  rw [h, funext hf]

theorem throw_if {ε τ : Type} (c : Prop) [Decidable c] (e : ε) (a b : Except ε τ) :
    (if c then (do throw e; a) else b) = if c then throw e else b := by
  split <;> rfl

local macro "body_shape" : tactic => `(tactic| (
  unfold body
  refine bind_same (congrArg _ (funext fun _ => funext fun s => ?_)) fun s => ?_
  · unfold kidStep
    dsimp only
    split
    · rfl
    · split
      · rfl
      · refine bind_same rfl fun x => ?_
        split
        · rfl
        · rfl
  · exact throw_if _ _ _ _))

theorem once_eq (r : String → Int → Int → Except FactoryError (WktNode × Int)) (text : String) (start level : Int) :
    parse_node.once (α := ℝ) r text start level =
      if level = 16 then throw (invalid (α := ℝ) "too many nesting levels") else
      if skip_space (α := ℝ) text start = Rs.slen text then throw (invalid (α := ℝ) "whitespace only string") else
      forIn [0:Rs.loopFuel] ((skip_space (α := ℝ) text start, "", false, false) : Tok) (fun _ s => tokStep text s)
        >>= rest r text start level := by
  unfold parse_node.once
  by_cases h1 : level = 16
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : skip_space (α := ℝ) text start = Rs.slen text
  · rw [ite_eq_left h2]; dsimp only; rw [ite_eq_left h2]; rfl
  rw [ite_eq_right h2]; dsimp only; rw [ite_eq_right h2]
  refine bind_same ?_ ?_
  · refine congrArg _ (funext fun _ => funext fun s => ?_)
    exact rfl
  · intro s
    unfold rest
    dsimp only
    by_cases h3 : skip_space (α := ℝ) text s.1 = Rs.slen text
    · rw [ite_eq_left h3, ite_eq_left h3]; rfl
    rw [ite_eq_right h3, ite_eq_right h3]
    generalize (Rs.getO (Rs.chars (Rs.sliceStr text (skip_space (α := ℝ) text s.1) (Rs.slen text))) 0).getD default = ch
    by_cases h4 : start > 0
    · rw [ite_eq_left h4]
      by_cases h5 : ch = ','
      · rw [ite_eq_left h5, ite_eq_left ⟨h4, h5⟩]
      rw [ite_eq_right h5, ite_eq_right (fun h : start > 0 ∧ ch = ',' => h5 h.2)]
      by_cases h6 : ch = ']' ∨ ch = ')'
      · rw [ite_eq_left h6, ite_eq_left ⟨h4, h6⟩]
      rw [ite_eq_right h6, ite_eq_right (fun h : start > 0 ∧ (ch = ']' ∨ ch = ')') => h6 h.2)]
      by_cases h7 : ch ≠ '[' ∧ ch ≠ '('
      · rw [ite_eq_left h7, ite_eq_left h7]; rfl
      rw [ite_eq_right h7, ite_eq_right h7]
      body_shape
    · rw [ite_eq_right h4, ite_eq_right (fun h : start > 0 ∧ ch = ',' => h4 h.1),
        ite_eq_right (fun h : start > 0 ∧ (ch = ']' ∨ ch = ')') => h4 h.1)]
      by_cases h7 : ch ≠ '[' ∧ ch ≠ '('
      · rw [ite_eq_left h7, ite_eq_left h7]; rfl
      rw [ite_eq_right h7, ite_eq_right h7]
      body_shape

/-! ## Tokens -/

/-- The characters that end a token outside quotes. -/
def Delim (c : Char) : Prop := (c = '[' ∨ c = '(' ∨ c = ',' ∨ c = ']' ∨ c = ')') ∨ Blank c

/-- A keyword or a number: not empty, no bracket, comma, blank nor opening quote. -/
def Bare (v : List Char) : Prop := v ≠ [] ∧ ∀ c ∈ v, ¬ Delim c ∧ c ≠ '"' ∧ c ≠ '“'

/-- Any text between quotes, quotes included. -/
def Quoted (v : List Char) : Prop := ∃ w, v = '"' :: (w ++ ['"'])

/-- Each quote doubled. -/
def esc : List Char → List Char
  | [] => []
  | c :: r => if c = '"' then '"' :: '"' :: esc r else c :: esc r

def Stops (r : List Char) : Prop := ∃ c, r.head? = some c ∧ Delim c

theorem tok_stop {text : String} {i : Int} {r : List Char} (h : At text i r) (hr : Stops r) (out : String) (p : Bool) :
    tokStep text (i, out, false, p) = pure (.done (i, out, false, p)) := by
  obtain ⟨c, hc, hd⟩ := hr
  have hne : r ≠ [] := by rintro rfl; simp at hc
  unfold tokStep
  dsimp only
  rw [ite_eq_right (by simpa using (at_lt_iff h).2 hne), at_char h, hc, ite_eq_left]
  simpa [Delim, Blank] using hd

theorem tok_bare {text : String} (v r : List Char) (hr : Stops r) (hv : ∀ c ∈ v, ¬ Delim c ∧ c ≠ '"' ∧ c ≠ '“') :
    ∀ (i : Int) (out : String), At text i (v ++ r) →
      ∃ j, Reach (tokStep text) v.length (i, out, false, false) (j, String.ofList (out.toList ++ v), false, false)
        ∧ At text j r := by
  induction v with
  | nil =>
    intro i out h
    exact ⟨i, .done (by simpa using tok_stop h hr out false), h⟩
  | cons c v ih =>
    intro i out h
    obtain ⟨hd, hq, ho⟩ := hv c (by simp)
    obtain ⟨j, hj, hat⟩ := ih (fun d hd => hv d (by simp [hd])) (i + c.utf8Size) (out.push c) (at_next h)
    refine ⟨j, .next ?_ (by simpa using hj), hat⟩
    unfold tokStep
    dsimp only
    rw [ite_eq_right (by simpa using (at_lt_iff h).2 (by simp)), at_char h]
    have e : (c :: v ++ r).head?.getD default = c := rfl
    rw [e, ite_eq_right (by simpa [Delim, Blank] using hd), ite_eq_right hq, at_slice h, startsWith_char, startsWith_char,
      ite_eq_right (by simpa using ho), ite_eq_right (by simp)]
    rfl

theorem tok_inside {text : String} (r : List Char) (hr : Stops r) (w : List Char) :
    ∀ (i : Int) (out : String), At text i (esc w ++ '"' :: r) →
      ∃ j, Reach (tokStep text) (w.length + 1) (i, out, true, false)
          (j, String.ofList (out.toList ++ (w ++ ['"'])), false, false) ∧ At text j r := by
  have q1 : Char.utf8Size '"' = 1 := by decide
  induction w with
  | nil =>
    intro i out h
    have h : At text i ('"' :: r) := h
    have hat := at_next_ascii h q1
    refine ⟨i + 1, .next ?_ (.done (by simpa using tok_stop hat hr _ false)), hat⟩
    unfold tokStep
    dsimp only
    have h1 : Rs.sliceStr (String.ofList ('"' :: r)) 1 (Rs.slen (String.ofList ('"' :: r))) = String.ofList r :=
      at_slice ⟨['"'], by simp, by simp [Rs.bytesOf, q1]⟩
    rw [ite_eq_right (by simpa using (at_lt_iff h).2 (by simp)), at_char h]
    have e : ('"' :: r).head?.getD default = '"' := rfl
    rw [e, ite_eq_right (by simp), ite_eq_left rfl, ite_eq_right (by simp), ite_eq_left (by simp), at_slice h, h1,
      startsWith_char, ite_eq_right]
    · rfl
    · obtain ⟨c, hc, hd⟩ := hr
      rw [hc]
      rintro hx
      have : c = '"' := by simpa using hx
      subst this
      revert hd; simp [Delim, Blank, Rs.isAsciiWs, Rs.cp]
  | cons c w ih =>
    intro i out h
    by_cases hc : c = '"'
    · subst hc
      have h : At text i ('"' :: '"' :: (esc w ++ '"' :: r)) := by simpa [esc] using h
      have hat := at_next_ascii (at_next_ascii h q1) q1
      obtain ⟨j, hj, hat'⟩ := ih (i + 1 + 1) (out.push '"') hat
      refine ⟨j, .next ?_ (by simpa using hj), hat'⟩
      unfold tokStep
      dsimp only
      have h1 : Rs.sliceStr (String.ofList ('"' :: '"' :: (esc w ++ '"' :: r))) 1
          (Rs.slen (String.ofList ('"' :: '"' :: (esc w ++ '"' :: r)))) = String.ofList ('"' :: (esc w ++ '"' :: r)) :=
        at_slice ⟨['"'], by simp, by simp [Rs.bytesOf, q1]⟩
      rw [ite_eq_right (by simpa using (at_lt_iff h).2 (by simp)), at_char h]
      have e : ('"' :: '"' :: (esc w ++ '"' :: r)).head?.getD default = '"' := rfl
      rw [e, ite_eq_right (by simp), ite_eq_left rfl, ite_eq_right (by simp), ite_eq_left (by simp), at_slice h, h1,
        startsWith_char, ite_eq_left (by simp), show i + 1 + 1 = i + 2 by ring]
    · have h : At text i (c :: (esc w ++ '"' :: r)) := by simpa [esc, hc] using h
      obtain ⟨j, hj, hat⟩ := ih (i + c.utf8Size) (out.push c) (at_next h)
      refine ⟨j, .next ?_ (by simpa using hj), hat⟩
      unfold tokStep
      dsimp only
      rw [ite_eq_right (by simpa using (at_lt_iff h).2 (by simp)), at_char h]
      have e : (c :: (esc w ++ '"' :: r)).head?.getD default = c := rfl
      rw [e, ite_eq_right (by simp), ite_eq_right hc, ite_eq_right (by simp), ite_eq_right (by simp)]
      rfl

theorem tok_quoted {text : String} (r : List Char) (hr : Stops r) (w : List Char) (i : Int)
    (h : At text i ('"' :: (esc w ++ '"' :: r))) :
    ∃ j, Reach (tokStep text) (w.length + 2) (i, "", false, false)
        (j, String.ofList ('"' :: (w ++ ['"'])), false, false) ∧ At text j r := by
  have q1 : Char.utf8Size '"' = 1 := by decide
  obtain ⟨j, hj, hat⟩ := tok_inside r hr w (i + 1) (String.push "" '"') (at_next_ascii h q1)
  refine ⟨j, .next ?_ (by simpa using hj), hat⟩
  unfold tokStep
  dsimp only
  rw [ite_eq_right (by simpa using (at_lt_iff h).2 (by simp)), at_char h]
  have e : ('"' :: (esc w ++ '"' :: r)).head?.getD default = '"' := rfl
  rw [e, ite_eq_right (by simp [Rs.isAsciiWs, Rs.cp]), ite_eq_left rfl, ite_eq_left (by simp)]
  rfl

/-! ## The writer -/

theorem locate_quote (a b : List Char) (ha : '"' ∉ a) (k : ℕ) :
    Rs.locate (Rs.pChar '"') (a ++ '"' :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons c a ih =>
    have hc : c ≠ '"' := fun e => ha (by simp [e])
    rw [List.cons_append, Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rw [Rs.pChar] at this
    rw [this]; simp; omega

theorem locate_no_quote (a : List Char) (ha : '"' ∉ a) (k : ℕ) : Rs.locate (Rs.pChar '"') a k = none := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons c a ih =>
    have hc : c ≠ '"' := fun e => ha (by simp [e])
    rw [Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rwa [Rs.pChar] at this

theorem esc_plain (a : List Char) (ha : '"' ∉ a) (b : List Char) : esc (a ++ b) = a ++ esc b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    have hc : c ≠ '"' := fun e => ha (by simp [e])
    simp [esc, hc, ih (fun h => ha (by simp [h]))]

theorem split_first (l : List Char) (h : '"' ∈ l) : ∃ a b, l = a ++ '"' :: b ∧ '"' ∉ a := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    by_cases hc : c = '"'
    · exact ⟨[], l, by simp [hc], by simp⟩
    · obtain ⟨a, b, e, ha⟩ := ih (by simpa [Ne.symm hc] using h)
      exact ⟨c :: a, b, by simp [e], by simp [ha, Ne.symm hc]⟩

theorem splitGo_quote (n : ℕ) (l : List Char) (hl : l.length ≤ n) :
    ['"', '"'].intercalate ((Rs.splitGo (Rs.pChar '"') n l).map String.toList) = esc l
      ∧ Rs.splitGo (Rs.pChar '"') n l ≠ [] := by
  induction n generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    subst this; simp [Rs.splitGo, esc, List.intercalate]
  | succ n ih =>
    by_cases h : '"' ∈ l
    · obtain ⟨a, b, rfl, ha⟩ := split_first l h
      have hb : b.length ≤ n := by simp at hl; omega
      obtain ⟨h1, h2⟩ := ih b hb
      have e : Rs.splitGo (Rs.pChar '"') (n + 1) (a ++ '"' :: b) = String.ofList a :: Rs.splitGo (Rs.pChar '"') n b := by
        rw [Rs.splitGo, locate_quote a b ha]
        have d : (a ++ '"' :: b).drop (0 + a.length + 1) = b := by
          rw [show a ++ '"' :: b = (a ++ ['"']) ++ b by simp]
          exact List.drop_left' (by simp)
        have t : (a ++ '"' :: b).take (0 + a.length) = a := by simp
        simp only [d, t]
      refine ⟨?_, by rw [e]; simp⟩
      rw [e, esc_plain a ha]
      obtain ⟨p, q, hpq⟩ := List.exists_cons_of_ne_nil h2
      rw [hpq] at h1 ⊢
      simp only [esc, ite_true, ← h1]
      simp [List.intercalate]
    · rw [Rs.splitGo, locate_no_quote l h]
      have := esc_plain l h []
      simp [esc] at this
      simp [this, List.intercalate]

theorem replace_quote (s : String) : (Rs.replace s (Rs.pChar '"') "\"\"").toList = esc s.toList := by
  unfold Rs.replace Rs.split
  rw [String.toList_intercalate]
  have := (splitGo_quote s.length s.toList (by rw [String.length_toList])).1
  simpa using this

/-- `s` is how the token `v` is written: as it is, or between quotes with each inner quote doubled. -/
inductive Written : List Char → List Char → Prop
  | bare {v : List Char} : Bare v → Written v v
  | quoted (w : List Char) : Written ('"' :: (w ++ ['"'])) ('"' :: (esc w ++ ['"']))

theorem written_exists {v : List Char} (h : Bare v ∨ Quoted v) : ∃ s, Written v s := by
  rcases h with h | ⟨w, rfl⟩
  · exact ⟨v, .bare h⟩
  · exact ⟨_, .quoted w⟩

theorem written_head {v s : List Char} (h : Written v s) : ∃ c t, s = c :: t ∧ ¬ Delim c := by
  cases h with
  | bare h =>
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil h.1
    exact ⟨c, t, rfl, (h.2 c (by simp)).1⟩
  | quoted w => exact ⟨'"', _, rfl, by simp [Delim, Blank, Rs.isAsciiWs, Rs.cp]⟩

theorem endsWith_quote (w : List Char) : Rs.endsWith (String.ofList (w ++ ['"'])) (Rs.pChar '"') = true := by
  unfold Rs.endsWith
  rw [List.any_eq_true]
  refine ⟨w.length, by simp, ?_⟩
  rw [String.toList_ofList, List.drop_left' rfl]
  simp [Rs.pChar, Rs.pFn]
  rfl

theorem escape_written {v : String} {s : List Char} (h : Written v.toList s) :
    (escape_quoted (α := ℝ) v).toList = s := by
  have q1 : Char.utf8Size '"' = 1 := by decide
  generalize hv : v.toList = l at h
  obtain rfl : v = String.ofList l := by rw [← hv, String.ofList_toList]
  unfold escape_quoted
  cases h with
  | bare h =>
    rw [ite_eq_right]
    · simp [Id.run, pure]
    · rintro ⟨⟨_, h2⟩, _⟩
      rw [startsWith_char] at h2
      obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil h.1
      exact (h.2 c (by simp)).2.1 (by simpa using h2)
  | quoted w =>
    have hl : Rs.slen (String.ofList ('"' :: (w ++ ['"']))) = (Rs.bytesOf w : Int) + 2 := by
      rw [slen_toList, String.toList_ofList, bytesOf_cons, bytesOf_append, q1]
      simp [Rs.bytesOf, q1]; ring
    by_cases hw : w = []
    · subst hw
      rw [ite_eq_right (by rw [hl]; simp [Rs.bytesOf])]
      simp [Id.run, pure, esc]
    · have hp := bytesOf_pos hw
      have hs : Rs.sliceStr (String.ofList ('"' :: (w ++ ['"']))) 1 (Rs.slen (String.ofList ('"' :: (w ++ ['"']))) - 1)
          = String.ofList w := by
        rw [hl]
        unfold Rs.sliceStr Rs.getStr
        rw [ite_eq_right (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega), String.toList_ofList]
        have e1 : ((Rs.bytesOf w : Int) + 2 - 1).toNat = Rs.bytesOf ('"' :: w) := by rw [bytesOf_cons, q1]; omega
        have e2 : (1 : Int).toNat = Rs.bytesOf ['"'] := by simp [Rs.bytesOf, q1]
        rw [e1, e2, show '"' :: (w ++ ['"']) = ('"' :: w) ++ ['"'] from rfl, takeBytes_append,
          show ('"' :: w) ++ ['"'] = ['"'] ++ (w ++ ['"']) from rfl, takeBytes_append]
        rfl
      rw [ite_eq_left ⟨⟨by rw [hl]; omega, by rw [startsWith_char]; rfl⟩, endsWith_quote ('"' :: w)⟩]
      show (("\"" ++ Rs.replace _ _ _).push '"').toList = _
      rw [hs, String.toList_push, String.toList_append, replace_quote, String.toList_ofList]
      simp

/-- Texts joined by commas. -/
def commas : List (List Char) → List Char
  | [] => []
  | a :: l => a ++ l.flatMap (',' :: ·)

theorem commas_cons (a b : List Char) (l : List (List Char)) : commas (a :: b :: l) = a ++ ',' :: commas (b :: l) := by
  simp [commas]

theorem once_text (r : WktNode → String) (t : WktNode) :
    (WktNode.to_wkt.once (α := ℝ) r t).toList = (escape_quoted (α := ℝ) t.value).toList
      ++ (if t.children = #[] then [] else '[' :: (commas (t.children.toList.map fun c => (r c).toList) ++ [']'])) := by
  have loop : ∀ (l : List WktNode) (k : ℕ) (out : String),
      (Id.run (forIn (l.mapIdx fun i x => (((i + (k + 1) : ℕ) : Int), x)) out
        (fun (x : Int × WktNode) (s : String) => (if x.1 > 0 then pure (.yield (s.push ',' ++ r x.2))
          else pure (.yield (s ++ r x.2)) : Id (ForInStep String))))).toList
        = out.toList ++ (l.map fun c => (r c).toList).flatMap (',' :: ·) := by
    intro l
    induction l with
    | nil => intro k out; simp [pure, Id.run]
    | cons a l ih =>
      intro k out
      rw [List.mapIdx_cons, List.forIn_cons]
      have := ih (k + 1) (out.push ',' ++ r a)
      simp only [show ∀ i, i + 1 + (k + 1) = i + (k + 1 + 1) by intro i; ring]
      have pos : ((0 + (k + 1) : ℕ) : Int) > 0 := by omega
      simp only [pos, ite_true, pure_bind]
      rw [this]
      simp
  unfold WktNode.to_wkt.once
  by_cases h : t.children = #[]
  · simp [h, Id.run, pure]
  · have h' : ¬ t.children.isEmpty = true := by simpa using h
    rw [ite_eq_right h]
    dsimp only
    rw [ite_eq_left h', ← Array.forIn_toList, Array.toList_mapIdx]
    have hc : t.children.toList ≠ [] := by simpa using h
    generalize t.children.toList = l at hc
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc
    have := loop l 0 ((escape_quoted (α := ℝ) t.value).push '[' ++ r a)
    rw [List.mapIdx_cons, List.forIn_cons]
    have z : ¬ (((0 : ℕ) : Int), a).1 > 0 := by simp
    rw [ite_eq_right z, pure_bind]
    rw [Id.run_bind, Id.run_pure, String.toList_push]
    refine (congrArg (· ++ [']']) this).trans ?_
    simp [commas]

/-! ## Written, then read -/

/-- A tree at most `n` levels deep whose values are keywords, numbers or quoted texts. The two sizes are the turns
the model gives a loop: the program has no such bound. -/
def Good : ℕ → WktNode → Prop
  | 0, _ => False
  | n + 1, t => (Bare t.value.toList ∨ Quoted t.value.toList) ∧ t.value.length < Rs.loopFuel
      ∧ t.children.size < Rs.loopFuel ∧ ∀ c ∈ t.children.toList, Good n c

noncomputable def text (n : ℕ) (t : WktNode) : List Char := (WktNode.to_wkt.deep (α := ℝ) n t).toList

theorem text_succ (n : ℕ) (t : WktNode) : text (n + 1) t = (escape_quoted (α := ℝ) t.value).toList
    ++ (if t.children = #[] then [] else '[' :: (commas (t.children.toList.map (text n)) ++ [']'])) :=
  once_text _ t

theorem text_mono (n m : ℕ) (h : n ≤ m) (t : WktNode) (ht : Good n t) : text m t = text n t := by
  induction n generalizing m t with
  | zero => exact ht.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [text_succ, text_succ, List.map_congr_left fun c hc => ih m (by omega) c (ht.2.2.2 c hc)]

theorem text_shape {n : ℕ} {t : WktNode} (ht : Good n t) :
    ∃ s, Written t.value.toList s ∧ text n t = s
      ++ (if t.children = #[] then [] else '[' :: (commas (t.children.toList.map (text (n - 1))) ++ [']'])) := by
  cases n with
  | zero => exact ht.elim
  | succ n =>
    obtain ⟨s, hs⟩ := written_exists ht.1
    exact ⟨s, hs, by rw [text_succ, escape_written hs]; rfl⟩

theorem text_head {n : ℕ} {t : WktNode} (ht : Good n t) : ∃ c l, text n t = c :: l ∧ ¬ Delim c := by
  obtain ⟨s, hs, e⟩ := text_shape ht
  obtain ⟨c, l, rfl, hc⟩ := written_head hs
  exact ⟨c, _, e, hc⟩

theorem solid_of {c : Char} {l : List Char} (h : ¬ Delim c) : Solid (c :: l) := by
  intro d hd hb
  obtain rfl : c = d := by simpa using hd
  exact h (.inr hb)

theorem solid_mark {c : Char} {l : List Char} (h : c = '[' ∨ c = '(' ∨ c = ',' ∨ c = ']' ∨ c = ')') : Solid (c :: l) := by
  intro d hd hb
  obtain rfl : c = d := by simpa using hd
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Blank, Rs.isAsciiWs, Rs.cp] at hb

theorem tok_written {text : String} {v s r : List Char} (h : Written v s) (hr : Stops r) (i : Int)
    (hat : At text i (s ++ r)) :
    ∃ j, Reach (tokStep text) v.length (i, "", false, false) (j, String.ofList v, false, false) ∧ At text j r := by
  cases h with
  | bare h => simpa using tok_bare v r hr h.2 i "" hat
  | quoted w => simpa using tok_quoted r hr w i (by simpa using hat)

/-- The first token of a written node is read, then the rest of the node. -/
theorem first_token {T : String} {t : WktNode} {s r : List Char} {i level : Int}
    (rec : String → Int → Int → Except FactoryError (WktNode × Int))
    (hs : Written t.value.toList s) (hl : t.value.length < Rs.loopFuel) (hr : Stops r) (hlev : level ≠ 16)
    (h : At T i (s ++ r)) :
    ∃ j, At T j r ∧ parse_node.once (α := ℝ) rec T i level = rest rec T i level (j, t.value, false, false) := by
  obtain ⟨c, l, rfl, hc⟩ := written_head hs
  have h0 := skip_none h (solid_of hc)
  obtain ⟨j, hj, hat⟩ := tok_written hs hr i h
  refine ⟨j, hat, ?_⟩
  rw [once_eq, ite_eq_right hlev, h0, ite_eq_right (by rw [at_end_iff h]; simp), reach_loop hj (by rwa [String.length_toList]), pure_bind,
    String.ofList_toList]

/-- What a read node leaves: the parser is on what follows the node, or just after the comma. -/
def Leaves (T : String) (i j : Int) (r : List Char) : Prop :=
  i < j ∧ (At T j r ∨ ∃ r', r = ',' :: r' ∧ At T j r')

theorem at_forward {T : String} {i j : Int} {a r : List Char} (h : At T i (a ++ r)) (h' : At T j r) (ha : a ≠ []) : i < j := by
  have h1 := at_len h
  have h2 := at_len h'
  have := bytesOf_pos ha
  rw [bytesOf_append] at h1; push_cast at h1; omega

theorem read_leaf {T : String} {t : WktNode} {s r : List Char} {i level : Int}
    (rec : String → Int → Int → Except FactoryError (WktNode × Int))
    (hs : Written t.value.toList s) (hl : t.value.length < Rs.loopFuel) (hc : t.children = #[]) (hlev : level ≠ 16)
    (hi : 0 < i) (h : At T i (s ++ r)) (hr : ∃ r', r = ',' :: r' ∨ r = ']' :: r') :
    ∃ j, parse_node.once (α := ℝ) rec T i level = .ok (t, j) ∧ Leaves T i j r := by
  have hstop : Stops r := by
    obtain ⟨r', rfl | rfl⟩ := hr
    · exact ⟨',', rfl, by simp [Delim]⟩
    · exact ⟨']', rfl, by simp [Delim]⟩
  obtain ⟨j, hat, e⟩ := first_token rec hs hl hstop hlev h
  have hne : s ≠ [] := by obtain ⟨c, l, rfl, _⟩ := written_head hs; simp
  have hf := at_forward h hat hne
  have ht : (⟨t.value, #[]⟩ : WktNode) = t := by cases t; simp_all
  obtain ⟨r', rfl | rfl⟩ := hr
  · refine ⟨j + 1, ?_, by omega, .inr ⟨r', rfl, at_next_ascii hat (by decide)⟩⟩
    rw [e]; unfold rest; dsimp only
    rw [skip_none hat (solid_mark (by simp)), ite_eq_right (by rw [at_end_iff hat]; simp), at_char hat,
      ite_eq_left ⟨hi, rfl⟩, ht]; rfl
  · refine ⟨j, ?_, hf, .inl hat⟩
    rw [e]; unfold rest; dsimp only
    rw [skip_none hat (solid_mark (by simp)), ite_eq_right (by rw [at_end_iff hat]; simp), at_char hat,
      ite_eq_right (by simp), ite_eq_left ⟨hi, by simp⟩, ht]; rfl

theorem kid_step {T : String} {c : WktNode} {i level : Int} {tx r : List Char} {nd : WktNode}
    (rec : String → Int → Int → Except FactoryError (WktNode × Int)) (hh : ∃ h l, tx = h :: l ∧ ¬ Delim h)
    (hat : At T i (tx ++ r)) {j : Int} (hr : rec T i (level + 1) = .ok (c, j)) (hl : Leaves T i j r) :
    kidStep rec T level (i, nd) =
      let index := skip_space (α := ℝ) T j
      if (index < Rs.slen T) ∧ ((Rs.startsWith (Rs.sliceStr T index (Rs.slen T)) (Rs.pChar ',')) = true) then
        pure (.yield (skip_space (α := ℝ) T (index + 1), { nd with children := nd.children.push c }))
      else pure (.yield (index, { nd with children := nd.children.push c })) := by
  obtain ⟨h, l, rfl, hd⟩ := hh
  unfold kidStep
  dsimp only
  have h1 : ¬ (h = ']' ∨ h = ')') := fun e => hd (.inl (by tauto))
  rw [ite_eq_right (by simpa using (at_lt_iff hat).2 (by simp)), at_char hat]
  simp only [List.cons_append, List.head?_cons, Option.getD_some, h1, ite_false, hr]
  show (if j ≤ i then _ else _) = _
  rw [ite_eq_right (by have := hl.1; omega)]

theorem read_kids {T : String} {level : Int} (rec : String → Int → Int → Except FactoryError (WktNode × Int))
    (tx : WktNode → List Char) (r : List Char) (cs : List WktNode) (hne : cs ≠ [])
    (hh : ∀ c ∈ cs, ∃ h l, tx c = h :: l ∧ ¬ Delim h)
    (hrec : ∀ c ∈ cs, ∀ i r, 0 < i → (∃ r', r = ',' :: r' ∨ r = ']' :: r') → At T i (tx c ++ r) →
      ∃ j, rec T i (level + 1) = .ok (c, j) ∧ Leaves T i j r) :
    ∀ (i : Int) (nd : WktNode), 0 < i → At T i (commas (cs.map tx) ++ ']' :: r) →
      ∃ j, Reach (kidStep rec T level) cs.length (i, nd) (j, { nd with children := nd.children ++ cs.toArray })
        ∧ At T j (']' :: r) := by
  induction cs with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    intro i nd hi h
    cases cs with
    | nil =>
      have h : At T i (tx c ++ ']' :: r) := by simpa [commas] using h
      obtain ⟨j, e, hl⟩ := hrec c (by simp) i _ hi ⟨r, .inr rfl⟩ h
      have hat : At T j (']' :: r) := by
        rcases hl.2 with h | ⟨r', e, _⟩
        · exact h
        · simp at e
      refine ⟨j, .next (u := (j, { nd with children := nd.children.push c })) ?_ (.done ?_), hat⟩
      · rw [kid_step rec (hh c (by simp)) h e hl]
        dsimp only
        rw [skip_none hat (solid_mark (by simp)), ite_eq_right]
        rw [at_slice hat, startsWith_char]; simp
      · unfold kidStep
        dsimp only
        rw [ite_eq_right (by simpa using (at_lt_iff hat).2 (by simp)), at_char hat, ite_eq_left (by simp)]
        simp
    | cons d cs =>
      have h : At T i (tx c ++ ',' :: (commas ((d :: cs).map tx) ++ ']' :: r)) := by
        have := commas_cons (tx c) (tx d) (cs.map tx)
        rw [List.map_cons, List.map_cons, this] at h
        simpa using h
      obtain ⟨j, e, hl⟩ := hrec c (by simp) i _ hi ⟨_, .inl rfl⟩ h
      obtain ⟨h0, l0, e0, hd0⟩ := hh d (by simp)
      have hnext : ∃ k, 0 < k ∧ At T k (commas ((d :: cs).map tx) ++ ']' :: r)
          ∧ kidStep rec T level (i, nd) = pure (.yield (k, { nd with children := nd.children.push c })) := by
        have shape : commas ((d :: cs).map tx) ++ ']' :: r = h0 :: (l0 ++ (cs.map tx).flatMap (',' :: ·) ++ ']' :: r) := by
          simp [commas, e0]
        have hsol : Solid (commas ((d :: cs).map tx) ++ ']' :: r) := by rw [shape]; exact solid_of hd0
        rw [kid_step rec (hh c (by simp)) h e hl]
        dsimp only
        have hij := hl.1
        rcases hl.2 with hat | ⟨r', e', hat⟩
        · have hat' := at_next_ascii hat (by decide)
          refine ⟨j + 1, by omega, hat', ?_⟩
          rw [skip_none hat (solid_mark (by simp)), skip_none hat' hsol, ite_eq_left]
          exact ⟨(at_lt_iff hat).2 (by simp), by rw [at_slice hat, startsWith_char]; simp⟩
        · obtain rfl : commas ((d :: cs).map tx) ++ ']' :: r = r' := by simpa using e'
          refine ⟨j, by omega, hat, ?_⟩
          rw [skip_none hat hsol, ite_eq_right]
          rw [at_slice hat, startsWith_char, shape]
          rintro ⟨_, hc⟩
          exact hd0 (.inl (by simp at hc; simp [hc]))
      obtain ⟨k, hk, hat, hs⟩ := hnext
      obtain ⟨j', hj', hat'⟩ := ih (by simp) (fun c hc => hh c (by simp [hc])) (fun c hc => hrec c (by simp [hc]))
        k { nd with children := nd.children.push c } hk hat
      exact ⟨j', .next hs (by simpa using hj'), hat'⟩

theorem read_branch {T : String} {t : WktNode} {s r : List Char} {i level : Int} (tx : WktNode → List Char)
    (rec : String → Int → Int → Except FactoryError (WktNode × Int))
    (hs : Written t.value.toList s) (hl : t.value.length < Rs.loopFuel) (hc : t.children ≠ #[])
    (hn : t.children.size < Rs.loopFuel) (hlev : level ≠ 16) (hi : 0 ≤ i)
    (hh : ∀ c ∈ t.children.toList, ∃ h l, tx c = h :: l ∧ ¬ Delim h)
    (hrec : ∀ c ∈ t.children.toList, ∀ i r, 0 < i → (∃ r', r = ',' :: r' ∨ r = ']' :: r') → At T i (tx c ++ r) →
      ∃ j, rec T i (level + 1) = .ok (c, j) ∧ Leaves T i j r)
    (h : At T i (s ++ '[' :: (commas (t.children.toList.map tx) ++ ']' :: r))) :
    ∃ j, parse_node.once (α := ℝ) rec T i level = .ok (t, j) ∧ i < j ∧ At T j r := by
  obtain ⟨j, hat, e⟩ := first_token rec hs hl ⟨'[', rfl, by simp [Delim]⟩ hlev h
  have hne : s ≠ [] := by obtain ⟨c, l, rfl, _⟩ := written_head hs; simp
  have hf := at_forward h hat hne
  have hat1 := at_next_ascii hat (by decide)
  have hc' : t.children.toList ≠ [] := by simpa using hc
  have hsol : Solid (commas (t.children.toList.map tx) ++ ']' :: r) := by
    obtain ⟨c, l, e⟩ := List.exists_cons_of_ne_nil hc'
    obtain ⟨h0, l0, e0, hd⟩ := hh c (by simp [e])
    rw [e]; simp only [List.map_cons, commas, e0, List.cons_append]; exact solid_of hd
  obtain ⟨k, hk, hat2⟩ := read_kids rec tx r t.children.toList hc' hh hrec (j + 1) ⟨t.value, #[]⟩ (by omega) hat1
  refine ⟨k + 1, ?_, ?_, at_next_ascii hat2 (by decide)⟩
  · rw [e]; unfold rest; dsimp only
    rw [skip_none hat (solid_mark (by simp)), ite_eq_right (by rw [at_end_iff hat]; simp), at_char hat,
      ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp)]
    unfold body
    rw [skip_none hat1 hsol, reach_loop hk (by simpa using hn), pure_bind, at_char hat2, ite_eq_right]
    · have ht : (⟨t.value, t.children⟩ : WktNode) = t := by cases t; rfl
      simp only [Array.empty_append, Array.toArray_toList, ht]
      rfl
    · rw [at_end_iff hat2]; simp
  · have := at_forward (a := s ++ '[' :: commas (t.children.toList.map tx)) (by simpa using h) hat2 (by simp)
    omega

theorem read_node {T : String} (n : ℕ) : ∀ (m : ℕ), n ≤ m → ∀ (t : WktNode) (level i : Int) (r : List Char), Good n t →
    level + n ≤ 16 → 0 ≤ i → At T i (text n t ++ r) →
    (t.children ≠ #[] → ∃ j, parse_node.deep (α := ℝ) m T i level = .ok (t, j) ∧ i < j ∧ At T j r)
    ∧ (0 < i → (∃ r', r = ',' :: r' ∨ r = ']' :: r') → ∃ j, parse_node.deep (α := ℝ) m T i level = .ok (t, j) ∧ Leaves T i j r) := by
  induction n with
  | zero => intro m _ t _ _ _ h; exact h.elim
  | succ n ih =>
    intro m hm t level i r ht hlev hi h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨s, hs, e⟩ := text_shape ht
    rw [e] at h
    have hl : level ≠ 16 := by push_cast at hlev; omega
    have branch : t.children ≠ #[] → ∃ j, parse_node.deep (α := ℝ) (m + 1) T i level = .ok (t, j) ∧ i < j ∧ At T j r := by
      intro hc
      rw [ite_eq_right hc] at h
      refine read_branch (text n) (parse_node.deep (α := ℝ) m) hs ht.2.1 hc ht.2.2.1 hl hi
        (fun c hc => text_head (ht.2.2.2 c hc)) ?_ (by simpa using h)
      intro c hc i r hi hr hat
      exact (ih m (by omega) c (level + 1) i r (ht.2.2.2 c hc) (by push_cast at hlev; omega) hi.le hat).2 hi hr
    refine ⟨branch, fun hi hr => ?_⟩
    by_cases hc : t.children = #[]
    · rw [ite_eq_left hc, List.append_nil] at h
      exact read_leaf (parse_node.deep (α := ℝ) m) hs ht.2.1 hc hl hi h hr
    · obtain ⟨j, e, hj, hat⟩ := branch hc
      exact ⟨j, e, hj, .inl hat⟩

/-- A WKT tree with a body, at most 16 levels deep, whose values are keywords, numbers or quoted texts (with any
character inside, quotes included), is written by `to_wkt` as a text `create_from` reads back as the same tree. -/
theorem tx_written_reads_back (t : WktNode) (ht : Good 16 t) (hc : t.children ≠ #[]) :
    WktNode.create_from (α := ℝ) (WktNode.to_wkt (α := ℝ) t) = .ok t := by
  have hf : 16 ≤ Rs.loopFuel + 1 := by unfold Rs.loopFuel; norm_num
  have hw : (WktNode.to_wkt (α := ℝ) t).toList = text 16 t := text_mono 16 (Rs.loopFuel + 1) hf t ht
  have h0 : At (WktNode.to_wkt (α := ℝ) t) 0 (text 16 t ++ []) := by
    have := at_start (WktNode.to_wkt (α := ℝ) t); rwa [hw, ← List.append_nil (text 16 t)] at this
  obtain ⟨j, e, _⟩ := (read_node 16 (Rs.loopFuel + 1) hf t 0 0 [] ht (by norm_num) le_rfl h0).1 hc
  have e : parse_node (α := ℝ) (WktNode.to_wkt (α := ℝ) t) 0 0 = .ok (t, j) := e
  unfold WktNode.create_from
  rw [e]; rfl

/-! ## Whatever the text -/

def ForInStep.last {σ : Type} : ForInStep σ → σ
  | .done s => s
  | .yield s => s

theorem loop_inv {ε σ : Type} {step : σ → Except ε (ForInStep σ)} (P : σ → Prop)
    (h : ∀ s, P s → ∀ u, step s = .ok u → P (ForInStep.last u)) {s t : σ} (hs : P s)
    (e : forIn [0:Rs.loopFuel] s (fun _ s => step s) = .ok t) : P t := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at e
  revert s
  generalize List.range' _ _ _ = l
  induction l with
  | nil => intro s hs e; cases e; exact hs
  | cons a l ih =>
    intro s hs e
    rw [List.forIn_cons] at e
    cases hu : step s with
    | error x => rw [hu] at e; cases e
    | ok u =>
      rw [hu] at e
      have := h s hs u hu
      cases u with
      | done b => cases e; exact this
      | yield b => exact ih this e

/-- Byte `i` of `T` is a character boundary, at `a` or after. -/
def Place (T : String) (a i : Int) : Prop := a ≤ i ∧ ∃ r, At T i r

theorem place_skip {T : String} {a i : Int} (h : Place T a i) : Place T a (skip_space (α := ℝ) T i) := by
  rw [skip_eq, Std.Legacy.Range.forIn_eq_forIn_range']
  revert i
  generalize List.range' _ _ _ = l
  induction l with
  | nil => intro i h; exact h
  | cons x l ih =>
    intro i h
    rw [List.forIn_cons]
    obtain ⟨ha, r, hr⟩ := h
    unfold spaceStep
    rw [at_char hr]
    split
    · exact ⟨ha, r, hr⟩
    · rename_i hc
      cases r with
      | nil => simp at hc
      | cons c r =>
        have hb : Blank c := by simpa [Blank] using hc
        exact ih ⟨by omega, r, at_next_ascii hr (blank_size hb)⟩

theorem place_tok {T : String} {a : Int} (s : Tok) (h : Place T a s.1) (u : ForInStep Tok)
    (e : tokStep T s = .ok u) : Place T a (ForInStep.last u).1 := by
  obtain ⟨ha, r, hr⟩ := h
  have q1 : Char.utf8Size '"' = 1 := by decide
  unfold tokStep at e
  dsimp only at e
  rw [at_char hr, at_slice hr, startsWith_char, startsWith_char] at e
  split at e
  · cases e; exact ⟨ha, r, hr⟩
  rename_i hlt
  cases r with
  | nil => exact absurd ((at_lt_iff hr).1 (by simpa using hlt)) (by simp)
  | cons c r =>
    have next : Place T a (s.1 + (c.utf8Size : Int)) := ⟨by omega, r, at_next hr⟩
    split at e
    · cases e; exact ⟨ha, _, hr⟩
    split at e
    · rename_i hc
      obtain rfl : c = '"' := hc
      rw [q1] at next
      split at e
      · cases e; exact next
      split at e
      · split at e
        · rename_i hq
          have h1 : Rs.sliceStr (String.ofList ('"' :: r)) 1 (Rs.slen (String.ofList ('"' :: r))) = String.ofList r :=
            at_slice ⟨['"'], by simp, by simp [Rs.bytesOf, q1]⟩
          rw [h1, startsWith_char] at hq
          cases r with
          | nil => simp at hq
          | cons d r =>
            obtain rfl : d = '"' := by simpa using hq
            cases e
            refine ⟨by show a ≤ s.1 + 2; omega, r, ?_⟩
            have := at_next_ascii (at_next_ascii hr q1) q1
            rwa [add_assoc] at this
        · cases e; exact next
      · cases e; exact next
    split at e
    · rename_i hc
      obtain rfl : c = '“' := by simpa using hc.2
      cases e; exact next
    split at e
    · rename_i hc
      obtain rfl : c = '”' := by simpa using hc.2
      cases e; exact next
    · cases e; exact next

/-- At most `n` levels of nodes. -/
def Within : ℕ → WktNode → Prop
  | 0, _ => False
  | n + 1, t => ∀ c ∈ t.children.toList, Within n c

theorem place_kid {T : String} {a level : Int} {d : ℕ}
    (rec : String → Int → Int → Except FactoryError (WktNode × Int))
    (hrec : ∀ i c j, Place T a i → rec T i (level + 1) = .ok (c, j) → Place T a j ∧ Within d c)
    (s : Kids) (h : Place T a s.1 ∧ ∀ c ∈ s.2.children.toList, Within d c) (u : ForInStep Kids)
    (e : kidStep rec T level s = .ok u) :
    Place T a (ForInStep.last u).1 ∧ ∀ c ∈ (ForInStep.last u).2.children.toList, Within d c := by
  unfold kidStep at e
  dsimp only at e
  split at e
  · cases e; exact h
  split at e
  · cases e; exact h
  cases hx : rec T s.1 (level + 1) with
  | error x => rw [hx] at e; cases e
  | ok x =>
    obtain ⟨c, j⟩ := x
    obtain ⟨hj, hc⟩ := hrec _ _ _ h.1 hx
    rw [hx] at e
    change (if j ≤ s.1 then _ else _) = _ at e
    have kids : ∀ x ∈ (s.2.children.push c).toList, Within d x := by
      intro x hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.2 x hx
      · exact hc
    have p1 := place_skip hj
    split at e
    · cases e
    split at e
    · rename_i hq
      obtain ⟨ha, r, hr⟩ := p1
      dsimp only at hq
      rw [at_slice hr, startsWith_char] at hq
      cases r with
      | nil => simp at hq
      | cons k r =>
        obtain rfl : k = ',' := by simpa using hq.2
        cases e
        exact ⟨place_skip ⟨by show a ≤ skip_space (α := ℝ) T j + 1; omega, r, at_next_ascii hr (by decide)⟩, kids⟩
    · cases e; exact ⟨p1, kids⟩

theorem read_bounds (T : String) (a : Int) (n : ℕ) : ∀ (i level : Int) (t : WktNode) (j : Int), Place T a i → 0 ≤ level →
    level ≤ 16 → parse_node.deep (α := ℝ) n T i level = .ok (t, j) → Place T a j ∧ Within (16 - level).toNat t := by
  induction n with
  | zero => intro i level t j _ _ _ e; cases e
  | succ n ih =>
    intro i level t j hi h0 h16 e
    change parse_node.once (α := ℝ) (parse_node.deep (α := ℝ) n) T i level = _ at e
    rw [once_eq] at e
    split at e
    · cases e
    rename_i hne
    obtain ⟨d, hd⟩ : ∃ d, (16 - level).toNat = d + 1 := ⟨(16 - level).toNat - 1, by omega⟩
    have hd' : (16 - (level + 1)).toNat = d := by omega
    rw [hd]
    split at e
    · cases e
    cases htok : (forIn [0:Rs.loopFuel] ((skip_space (α := ℝ) T i, "", false, false) : Tok) (fun _ s => tokStep T s) :
        Except FactoryError Tok) with
    | error x => rw [htok] at e; cases e
    | ok s =>
      have hs := loop_inv (fun s : Tok => Place T a s.1) (fun s h u e => place_tok s h u e) (place_skip hi) htok
      rw [htok] at e
      change rest _ T i level s = _ at e
      unfold rest at e
      dsimp only at e
      have p1 := place_skip hs
      split at e
      · cases e
      rename_i hend
      obtain ⟨ha, r, hr⟩ := p1
      rw [at_char hr] at e
      cases r with
      | nil => exact absurd ((at_end_iff hr).2 rfl) hend
      | cons c r =>
        rw [show (c :: r).head?.getD default = c from rfl] at e
        by_cases g1 : i > 0 ∧ c = ','
        · rw [ite_eq_left g1] at e
          obtain rfl := g1.2
          cases e
          exact ⟨⟨by omega, r, at_next_ascii hr (by decide)⟩, by intro c hc; simp at hc⟩
        rw [ite_eq_right g1] at e
        by_cases g2 : i > 0 ∧ (c = ']' ∨ c = ')')
        · rw [ite_eq_left g2] at e
          cases e; exact ⟨⟨ha, _, hr⟩, by intro c hc; simp at hc⟩
        rw [ite_eq_right g2] at e
        by_cases hopen : c ≠ '[' ∧ c ≠ '('
        · rw [ite_eq_left hopen] at e; cases e
        rw [ite_eq_right hopen] at e
        have hc1 : c.utf8Size = 1 := by
          have : c = '[' ∨ c = '(' := by tauto
          rcases this with rfl | rfl <;> decide
        unfold body at e
        have p2 : Place T a (skip_space (α := ℝ) T (skip_space (α := ℝ) T s.1 + 1)) :=
          place_skip ⟨by omega, r, at_next_ascii hr hc1⟩
        cases hk : (forIn [0:Rs.loopFuel] ((skip_space (α := ℝ) T (skip_space (α := ℝ) T s.1 + 1), ⟨s.2.1, #[]⟩) : Kids)
            (fun _ s => kidStep (parse_node.deep (α := ℝ) n) T level s) : Except FactoryError Kids) with
        | error x => rw [hk] at e; cases e
        | ok k =>
          have hkid := loop_inv (fun s : Kids => Place T a s.1 ∧ ∀ c ∈ s.2.children.toList, Within d c)
            (fun s h u e => place_kid _ (fun i c j hi e => hd' ▸ ih i (level + 1) c j hi (by omega) (by omega) e) s h u e)
            ⟨p2, by intro c hc; simp at hc⟩ hk
          rw [hk] at e
          change (if _ then _ else _) = _ at e
          obtain ⟨⟨hka, r2, hr2⟩, hw⟩ := hkid
          rw [at_char hr2] at e
          cases r2 with
          | nil => rw [ite_eq_left (.inl ((at_end_iff hr2).2 rfl))] at e; cases e
          | cons c2 r2 =>
            by_cases h2 : c2 = ']' ∨ c2 = ')'
            · have hc2 : c2.utf8Size = 1 := by rcases h2 with rfl | rfl <;> decide
              have fin : Place T a (k.1 + 1) := ⟨by omega, r2, at_next_ascii hr2 hc2⟩
              rcases h2 with rfl | rfl <;>
                (rw [ite_eq_right (by rw [at_end_iff hr2]; simp)] at e; cases e; exact ⟨fin, hw⟩)
            · rw [ite_eq_left (.inr (by simp only [List.head?_cons]; split <;> simp_all))] at e; cases e

/-- Whatever the text, a node read from a character boundary `i` leaves the parser on a character boundary of the
text, not before `i`, and the node has at most `16 - level` levels. -/
theorem tx_parser_stays_in_text (T : String) (i level : Int) (t : WktNode) (j : Int) (hi : ∃ r, At T i r) (h0 : 0 ≤ level)
    (h16 : level ≤ 16) (e : parse_node (α := ℝ) T i level = .ok (t, j)) :
    i ≤ j ∧ j ≤ Rs.slen T ∧ (∃ r, At T j r) ∧ Within (16 - level).toNat t := by
  obtain ⟨⟨h, r, hr⟩, hw⟩ := read_bounds T i (Rs.loopFuel + 1) i level t j ⟨le_rfl, hi⟩ h0 h16 e
  have := at_len hr
  exact ⟨h, by omega, ⟨r, hr⟩, hw⟩

/-- No text gives a tree more than 16 levels deep. -/
theorem tx_read_depth (T : String) (t : WktNode) (e : WktNode.create_from (α := ℝ) T = .ok t) : Within 16 t := by
  unfold WktNode.create_from at e
  cases h : parse_node (α := ℝ) T 0 0 with
  | error x => rw [h] at e; cases e
  | ok x =>
    obtain ⟨t', j⟩ := x
    rw [h] at e; cases e
    exact (tx_parser_stays_in_text T 0 0 t j ⟨_, at_start T⟩ le_rfl (by norm_num) h).2.2.2

/-! ## Equality -/

theorem zip_all (r : WktNode → WktNode → Bool) (a : List WktNode) : ∀ b : List WktNode,
    (∀ x ∈ a, ∀ y, r x y = true ↔ x = y) → ((a.length = b.length ∧ (a.zip b).all (fun x => r x.1 x.2) = true) ↔ a = b) := by
  induction a with
  | nil => intro b _; cases b <;> simp
  | cons x a ih =>
    intro b h
    cases b with
    | nil => simp
    | cons y b =>
      have h1 := h x (by simp) y
      have h2 := ih b (fun z hz => h z (by simp [hz]))
      simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.cons.injEq, ← h2, ← h1]
      constructor
      · rintro ⟨h, h', h''⟩; exact ⟨h', by omega, h''⟩
      · rintro ⟨h, h', h''⟩; exact ⟨by omega, h, h''⟩

theorem beq_deep (n : ℕ) : ∀ m, n ≤ m → ∀ a b, Within n a → (WktNode.beq.deep (α := ℝ) m a b = true ↔ a = b) := by
  induction n with
  | zero => intro m _ a b h; exact h.elim
  | succ n ih =>
    intro m hm a b h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    change WktNode.beq.once (α := ℝ) (WktNode.beq.deep (α := ℝ) m) a b = true ↔ _
    obtain ⟨av, ac⟩ := a
    obtain ⟨bv, bc⟩ := b
    have key := zip_all (WktNode.beq.deep (α := ℝ) m) ac.toList bc.toList (fun x hx y => ih m (by omega) x y (h x hx))
    unfold WktNode.beq.once
    have e : (ac.zip bc).all (fun x => WktNode.beq.deep (α := ℝ) m x.1 x.2)
        = (ac.toList.zip bc.toList).all (fun x => WktNode.beq.deep (α := ℝ) m x.1 x.2) := by
      rw [← Array.toList_zip, Array.all_toList]
    simp only [e, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, WktNode.mk.injEq]
    rw [show (ac = bc) ↔ ac.toList = bc.toList from Array.toList_inj.symm, ← key]
    simp

/-- `==` on two trees is equality of every value and every child, in order, for a first tree any text can give. -/
theorem tx_node_beq_iff (a b : WktNode) (h : Within 16 a) : WktNode.beq (α := ℝ) a b = true ↔ a = b :=
  beq_deep 16 (Rs.loopFuel + 1) (by unfold Rs.loopFuel; norm_num) a b h

end ProjModel.TxWktNode
