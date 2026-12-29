import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s00

/-! # The PROJJSON writer: strings and nesting -/

namespace ProjModel.TxJsonWriter

open ProjModel Gen.iso19111.json

variable {α : Type} [Num α]

/-- The four hexadecimal digits of a control character, as the writer makes them. -/
def hex4 (c : Char) : List Char :=
  (Rs.padLeft 4 '0' (String.ofList ((Nat.toDigits 16 (Int.toNat (Rs.cp c))).map Char.toUpper))).toList

/-- What the writer puts for one character. -/
def esc (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\'] else if c = '\x08' then ['\\', 'b']
  else if c = '\x0c' then ['\\', 'f'] else if c = '\n' then ['\\', 'n'] else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't'] else if c < ' ' then '\\' :: 'u' :: hex4 c else [c]

/-- The value of a hexadecimal digit. -/
def hexDigit (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none

/-- The character of `\uXXXX`. -/
def fromHex (a b c d : Char) : Option Char := do
  let a ← hexDigit a
  let b ← hexDigit b
  let c ← hexDigit c
  let d ← hexDigit d
  some (Char.ofNat (4096 * a + 256 * b + 16 * c + d))

/-- The character of a two-character escape (RFC 8259, section 7). -/
def short (c : Char) : Option Char :=
  if c = '"' then some '"' else if c = '\\' then some '\\' else if c = '/' then some '/' else if c = 'b' then some '\x08'
  else if c = 'f' then some '\x0c' else if c = 'n' then some '\n' else if c = 'r' then some '\r'
  else if c = 't' then some '\t' else none

/-- A reader of JSON strings, after the first quote: the text up to the closing quote, and what follows it. A control
character that is not escaped is refused. -/
def unesc (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: r =>
    if c = '"' then some (acc, r)
    else if c = '\\' then
      match r with
      | [] => none
      | e :: r =>
        if e = 'u' then
          match r with
          | a :: b :: c :: d :: r => (fromHex a b c d).bind fun x => unesc (acc ++ [x]) r
          | _ => none
        else (short e).bind fun x => unesc (acc ++ [x]) r
    else if c < ' ' then none else unesc (acc ++ [c]) r

theorem control_cases (c : Char) (h : c < ' ') : c ∈ (List.range 32).map Char.ofNat := by
  rw [List.mem_map]
  have : c.toNat < 32 := h
  exact ⟨c.toNat, List.mem_range.2 this, Char.ofNat_toNat c⟩

theorem hex4_control : ∀ c ∈ (List.range 32).map Char.ofNat, ∃ a b d e, hex4 c = [a, b, d, e] ∧ fromHex a b d e = some c
    ∧ ¬ a < ' ' ∧ ¬ b < ' ' ∧ ¬ d < ' ' ∧ ¬ e < ' ' := by
  intro c hc
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, _, _, _, by unfold hex4 Rs.padLeft; simp; rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem unesc_short (e x : Char) (acc r : List Char) (h : short e = some x) (he : e ≠ 'u') :
    unesc acc ('\\' :: e :: r) = unesc (acc ++ [x]) r := by
  conv_lhs => rw [unesc.eq_def]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right he, h]
  rfl

theorem unesc_hex (a b c d x : Char) (acc r : List Char) (h : fromHex a b c d = some x) :
    unesc acc ('\\' :: 'u' :: a :: b :: c :: d :: r) = unesc (acc ++ [x]) r := by
  conv_lhs => rw [unesc.eq_def]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl, h]
  rfl

theorem unesc_one (c : Char) (acc r : List Char) : unesc acc (esc c ++ r) = unesc (acc ++ [c]) r := by
  unfold esc
  split
  · next h => subst h; exact unesc_short _ _ _ _ rfl (by decide)
  split
  · next h => subst h; exact unesc_short _ _ _ _ rfl (by decide)
  split
  · next h => subst h; exact unesc_short _ _ _ _ rfl (by decide)
  split
  · next h => subst h; exact unesc_short _ _ _ _ rfl (by decide)
  split
  · next h => subst h; exact unesc_short _ _ _ _ rfl (by decide)
  split
  · next h => subst h; exact unesc_short _ _ _ _ rfl (by decide)
  split
  · next h => subst h; exact unesc_short _ _ _ _ rfl (by decide)
  split
  · next h =>
    obtain ⟨a, b, d, e, h1, h2, -⟩ := hex4_control c (control_cases c h)
    rw [h1]
    exact unesc_hex _ _ _ _ _ _ _ h2
  · next h1 h2 _ _ _ _ _ h3 =>
    conv_lhs => rw [List.singleton_append, unesc.eq_def]
    dsimp only
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem unesc_esc (text rest : List Char) : ∀ acc,
    unesc acc (text.flatMap esc ++ '"' :: rest) = some (acc ++ text, rest) := by
  induction text with
  | nil =>
    intro acc
    rw [List.flatMap_nil, List.nil_append, unesc.eq_def]
    dsimp only
    rw [ite_eq_left rfl, List.append_nil]
  | cons c l ih =>
    intro acc
    rw [List.flatMap_cons, List.append_assoc, unesc_one, ih]
    simp

theorem esc_printable (c : Char) : ∀ d ∈ esc c, ¬ d < ' ' := by
  unfold esc
  repeat' split
  all_goals try (intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide)
  · next h =>
    obtain ⟨a, b, d, e, h1, -, h3, h4, h5, h6⟩ := hex4_control c (control_cases c h)
    rw [h1]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    all_goals assumption
  · next h => intro d hd; rw [List.mem_singleton.1 hd]; exact h

theorem string_raw_eq (w : Writer) (text : String) :
    (Writer.string_raw (α := α) w text).out.toList = w.out.toList ++ '"' :: (text.toList.flatMap esc ++ ['"']) := by
  have key : ∀ (l : List Char) (s : Writer) (f : Char → Writer → Id (ForInStep Writer)),
      (∀ c s, ∃ t, f c s = pure (.yield t) ∧ t.out.toList = s.out.toList ++ esc c) →
      (forIn l s f : Id Writer).out.toList = s.out.toList ++ l.flatMap esc := by
    intro l
    induction l with
    | nil => intro s f _; simp [pure, List.forIn_nil]
    | cons c l ih =>
      intro s f hf
      obtain ⟨t, h1, h2⟩ := hf c s
      rw [List.forIn_cons, h1, pure_bind]
      change (forIn l t f : Id Writer).out.toList = _
      rw [ih t f hf, h2, List.flatMap_cons, List.append_assoc]
  unfold Writer.string_raw
  dsimp only
  rw [Rs.chars, ← Array.forIn_toList, List.toList_toArray]
  change (String.push _ _).toList = _
  rw [String.toList_push]
  refine (congrArg (· ++ ['"']) (key text.toList _ _ ?_)).trans ?_
  · intro c s
    split
    · exact ⟨_, rfl, by simp [esc]⟩
    · exact ⟨_, rfl, by simp [esc]⟩
    · exact ⟨_, rfl, by simp [esc]⟩
    · exact ⟨_, rfl, by simp [esc]⟩
    · exact ⟨_, rfl, by simp [esc]⟩
    · exact ⟨_, rfl, by simp [esc]⟩
    · exact ⟨_, rfl, by simp [esc]⟩
    · next h1 h2 h3 h4 h5 h6 h7 =>
      have e : esc c = if c < ' ' then '\\' :: 'u' :: hex4 c else [c] := by
        unfold esc
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7]
      rw [e]
      split
      · exact ⟨_, rfl, by simp [hex4]⟩
      · exact ⟨_, rfl, by simp⟩
  · simp

/-- A string is written between quotes so that a reader of JSON strings finds the same text and stops at the closing
quote, whatever is written after: no text can end the string early, and no control character is lost or refused. -/
theorem tx_json_string_reads_back (w : Writer) (text : String) (rest : List Char) :
    ∃ r, (Writer.string_raw (α := α) w text).out.toList ++ rest = w.out.toList ++ '"' :: r
      ∧ unesc [] r = some (text.toList, rest) := by
  refine ⟨text.toList.flatMap esc ++ '"' :: rest, ?_, by simpa using unesc_esc text.toList rest []⟩
  rw [string_raw_eq]; simp

/-- Nothing written for a text is a control character, below `0x20`: JSON (RFC 8259, section 7) does not allow one in a
string. -/
theorem tx_json_string_no_controls (w : Writer) (text : String) :
    ∃ r, (Writer.string_raw (α := α) w text).out.toList = w.out.toList ++ r ∧ ∀ c ∈ r, 0x20 ≤ c.toNat := by
  refine ⟨_, string_raw_eq w text, ?_⟩
  have key : ∀ c ∈ '"' :: (text.toList.flatMap esc ++ ['"']), ¬ c < ' ' := by
    intro c hc
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨d, _, hd⟩ | rfl
    · decide
    · exact esc_printable d c hd
    · decide
  intro c hc
  exact Nat.le_of_not_lt (key c hc)

theorem end_start (w : Writer) (hi : 0 ≤ w.indent) (hm : w.indent ≤ 2 ^ 64 - 1) (c : Char) :
    let v := Writer.end_container (α := α) { w with out := w.out.push c, indent := w.indent + 1, stack := w.stack.push { has_child := false, expect_value := false } }
    v = { w with out := w.out.push c } := by
  have h : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (w.indent + 1 - 1)) = w.indent := by
    unfold Rs.imax Rs.imin; rw [Int.add_sub_cancel, min_eq_right hm, max_eq_right hi]
  unfold Writer.end_container
  dsimp only
  rw [h]
  simp [Id.run]
  rfl

theorem before_indent (w : Writer) : (Writer.before_value (α := α) w).indent = w.indent := by
  unfold Writer.before_value Writer.separator Writer.newline
  simp only [Id.run]
  repeat' split
  all_goals rfl

/-- An object opened and closed at once is `{}`: the writer is then as it was before, with these two characters
after the separator. -/
theorem tx_json_empty_object (w : Writer) (hi : 0 ≤ w.indent) (hm : w.indent ≤ 2 ^ 64 - 1) :
    Writer.end_object (α := α) (Writer.start_object (α := α) w)
      = { Writer.before_value (α := α) w with out := ((Writer.before_value (α := α) w).out.push '{').push '}' } := by
  have := end_start (α := α) (Writer.before_value (α := α) w) (by rwa [before_indent]) (by rwa [before_indent]) '{'
  unfold Writer.end_object Writer.start_object
  dsimp only at this
  exact congrArg (fun v : Writer => { v with out := v.out.push '}' }) this

/-- The same for an array: `[]`. -/
theorem tx_json_empty_array (w : Writer) (hi : 0 ≤ w.indent) (hm : w.indent ≤ 2 ^ 64 - 1) :
    Writer.end_array (α := α) (Writer.start_array (α := α) w)
      = { Writer.before_value (α := α) w with out := ((Writer.before_value (α := α) w).out.push '[').push ']' } := by
  have := end_start (α := α) (Writer.before_value (α := α) w) (by rwa [before_indent]) (by rwa [before_indent]) '['
  unfold Writer.end_array Writer.start_array
  dsimp only at this
  exact congrArg (fun v : Writer => { v with out := v.out.push ']' }) this

end ProjModel.TxJsonWriter
