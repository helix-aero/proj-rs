import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.insert

/-! # `iso19111::insert`, `iso19111::factory`: the texts written into SQL

What `quote`, `quote_identifier` and `escape_like` write is read back as the text given, whatever it holds. -/

namespace ProjModel.Gen.iso19111.insert.M2

open Gen.iso19111

variable {α : Type} [Num α]

/-- Each `c` of a text becomes `r`. -/
def sub (c : Char) (r : List Char) (l : List Char) : List Char := l.flatMap fun x => if x = c then r else [x]

theorem sub_append (c : Char) (r a b : List Char) : sub c r (a ++ b) = sub c r a ++ sub c r b := by
  simp [sub]

theorem sub_none (c : Char) (r a : List Char) (h : c ∉ a) : sub c r a = a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have hx : x ≠ c := fun e => h (by simp [e])
    have := ih (fun e => h (by simp [e]))
    simp only [sub, List.flatMap_cons, hx, ite_false, List.singleton_append] at this ⊢
    rw [this]

theorem locate_char (c : Char) (a b : List Char) (ha : c ∉ a) (k : ℕ) :
    Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons x a ih =>
    have hc : x ≠ c := fun e => ha (by simp [e])
    rw [List.cons_append, Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rw [Rs.pChar] at this
    rw [this]; simp; omega

theorem locate_no_char (c : Char) (a : List Char) (ha : c ∉ a) (k : ℕ) : Rs.locate (Rs.pChar c) a k = none := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons x a ih =>
    have hc : x ≠ c := fun e => ha (by simp [e])
    rw [Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rwa [Rs.pChar] at this

theorem split_first (c : Char) (l : List Char) (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hc : x = c
    · exact ⟨[], l, by simp [hc], by simp⟩
    · obtain ⟨a, b, e, ha⟩ := ih (by simpa [Ne.symm hc] using h)
      exact ⟨x :: a, b, by simp [e], by simp [ha, Ne.symm hc]⟩

theorem splitGo_char (c : Char) (r : List Char) (n : ℕ) (l : List Char) (hl : l.length ≤ n) :
    r.intercalate ((Rs.splitGo (Rs.pChar c) n l).map String.toList) = sub c r l
      ∧ Rs.splitGo (Rs.pChar c) n l ≠ [] := by
  induction n generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    subst this; simp [Rs.splitGo, sub, List.intercalate]
  | succ n ih =>
    by_cases h : c ∈ l
    · obtain ⟨a, b, rfl, ha⟩ := split_first c l h
      have hb : b.length ≤ n := by simp at hl; omega
      obtain ⟨h1, h2⟩ := ih b hb
      have e : Rs.splitGo (Rs.pChar c) (n + 1) (a ++ c :: b) = String.ofList a :: Rs.splitGo (Rs.pChar c) n b := by
        rw [Rs.splitGo, locate_char c a b ha]
        have d : (a ++ c :: b).drop (0 + a.length + 1) = b := by
          rw [show a ++ c :: b = (a ++ [c]) ++ b by simp]
          exact List.drop_left' (by simp)
        have t : (a ++ c :: b).take (0 + a.length) = a := by simp
        simp only [d, t]
      refine ⟨?_, by rw [e]; simp⟩
      rw [e, sub_append, sub_none c r a ha]
      obtain ⟨p, q, hpq⟩ := List.exists_cons_of_ne_nil h2
      have s1 : sub c r (c :: b) = r ++ sub c r b := by simp [sub]
      rw [hpq] at h1 ⊢
      rw [s1, ← h1]
      simp [List.intercalate]
    · rw [Rs.splitGo, locate_no_char c l h, sub_none c r l h]
      simp [List.intercalate]

/-- `str::replace` of a character: each one becomes the new text, nothing else changes. -/
theorem replace_char (s : String) (c : Char) (r : String) :
    (Rs.replace s (Rs.pChar c) r).toList = sub c r.toList s.toList := by
  unfold Rs.replace Rs.split
  rw [String.toList_intercalate]
  have := (splitGo_char c r.toList s.length s.toList (by rw [String.length_toList])).1
  simpa using this

/-- How SQL reads what follows the opening `q` of a literal: `qq` is one `q`, a single `q` closes the literal. The text
and what follows the literal. -/
def readLiteral (q : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | [c] => if c = q then some ([], []) else none
  | c :: d :: t =>
    if c = q then
      if d = q then (readLiteral q t).map fun p => (q :: p.1, p.2) else some ([], d :: t)
    else (readLiteral q (d :: t)).map fun p => (c :: p.1, p.2)

theorem readLiteral_sub (q : Char) (l rest : List Char) (h : rest.head? ≠ some q) :
    readLiteral q (sub q [q, q] l ++ q :: rest) = some (l, rest) := by
  induction l with
  | nil =>
    cases rest with
    | nil => simp [sub, readLiteral]
    | cons d t =>
      have : d ≠ q := by simpa using h
      simp [sub, readLiteral, this]
  | cons c l ih =>
    by_cases hc : c = q
    · subst hc
      have e : sub c [c, c] (c :: l) = c :: c :: sub c [c, c] l := by simp [sub]
      rw [e, List.cons_append, List.cons_append, readLiteral]
      simp [ih]
    · have e : sub q [q, q] (c :: l) = c :: sub q [q, q] l := by simp [sub, hc]
      rw [e, List.cons_append]
      obtain ⟨d, t, hd⟩ : ∃ d t, sub q [q, q] l ++ q :: rest = d :: t := List.exists_cons_of_ne_nil (by simp)
      rw [hd] at ih ⊢
      rw [readLiteral]
      simp [hc, ih]

/-- Whatever the text holds, `'` followed by `quote text` and `'` is one SQL literal whose value is the text: a name
with a quote in it cannot end the literal and run as SQL. -/
theorem quote_reads_back (text rest : String) (h : rest.toList.head? ≠ some '\'') :
    readLiteral '\'' ((quote (α := α) text).toList ++ '\'' :: rest.toList) = some (text.toList, rest.toList) := by
  unfold quote
  rw [replace_char]
  exact readLiteral_sub '\'' text.toList rest.toList h

/-- Two different texts are written differently. -/
theorem quote_injective (a b : String) (h : quote (α := α) a = quote (α := α) b) : a = b := by
  have ha := quote_reads_back (α := α) a "" (by simp)
  have hb := quote_reads_back (α := α) b "" (by simp)
  rw [h, hb] at ha
  exact String.toList_inj.mp (by simpa using (Prod.mk.inj (Option.some.inj ha)).1.symm)

/-- A text without a quote is written as it is. -/
theorem quote_plain (text : String) (h : '\'' ∉ text.toList) : quote (α := α) text = text := by
  apply String.toList_inj.mp
  unfold quote
  rw [replace_char, sub_none _ _ _ h]

/-- `optional` never confuses a missing text with a text, not even with the text `NULL`. -/
theorem optional_injective (a b : Option String) (h : optional (α := α) a = optional (α := α) b) : a = b := by
  have key : ∀ t : String, optional (α := α) (some t) ≠ optional (α := α) none := by
    intro t e
    have := congrArg (fun s => s.toList.head?) e
    simp [optional] at this
  cases a with
  | none => cases b with
    | none => rfl
    | some b => exact absurd h.symm (key b)
  | some a => cases b with
    | none => exact absurd h (key a)
    | some b =>
      have := congrArg String.toList h
      simp only [optional, String.toList_append] at this
      simp only [List.append_assoc] at this
      have := List.append_cancel_left this
      exact congrArg some (quote_injective (α := α) a b (String.toList_inj.mp (List.append_cancel_right this)))

/-- `quote_identifier` writes one SQL identifier whose name is the text given, double quotes included. -/
theorem quote_identifier_reads_back (name rest : String) (h : rest.toList.head? ≠ some '"') :
    ∃ body, (factory.quote_identifier (α := α) name).toList ++ rest.toList = '"' :: body
      ∧ readLiteral '"' body = some (name.toList, rest.toList) := by
  refine ⟨sub '"' ['"', '"'] name.toList ++ '"' :: rest.toList, ?_, readLiteral_sub '"' name.toList rest.toList h⟩
  unfold factory.quote_identifier
  rw [String.toList_append, String.toList_append, replace_char]
  simp

/-- The texts a `LIKE` pattern with the escape character `\` accepts, letter case aside. -/
inductive Like : List Char → List Char → Prop
  | nil : Like [] []
  | escaped (c : Char) {p t : List Char} : Like p t → Like ('\\' :: c :: p) (c :: t)
  | one (c : Char) {p t : List Char} : Like p t → Like ('_' :: p) (c :: t)
  | any (u : List Char) {p t : List Char} : Like p t → Like ('%' :: p) (u ++ t)
  | plain (c : Char) {p t : List Char} : c ≠ '\\' → c ≠ '_' → c ≠ '%' → Like p t → Like (c :: p) (c :: t)

def special (c : Char) : Prop := c = '\\' ∨ c = '_' ∨ c = '%'
instance : DecidablePred special := fun c => by unfold special; infer_instance

/-- `escape_like` puts `\` before each `\`, `_` and `%`, and changes nothing else. -/
theorem escape_like_spec (text : String) :
    (factory.escape_like (α := α) text).toList
      = text.toList.flatMap fun c => if special c then ['\\', c] else [c] := by
  unfold factory.escape_like
  rw [replace_char, replace_char, replace_char]
  induction text.toList with
  | nil => rfl
  | cons c l ih =>
    have s : ∀ (q : Char) (r : List Char) (x : Char) (m : List Char), sub q r (x :: m) = sub q r [x] ++ sub q r m := by
      intro q r x m; simp [sub]
    rw [s, sub_append, sub_append, ih, List.flatMap_cons]
    congr 1
    by_cases h1 : c = '\\'
    · subst h1; decide
    by_cases h2 : c = '_'
    · subst h2; decide
    by_cases h3 : c = '%'
    · subst h3; decide
    simp [sub, special, h1, h2, h3]

theorem like_escaped (l p t : List Char) :
    Like ((l.flatMap fun c => if special c then ['\\', c] else [c]) ++ p) t ↔ ∃ u, t = l ++ u ∧ Like p u := by
  induction l generalizing t with
  | nil => simp
  | cons c l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    by_cases h : special c
    · simp only [h, ite_true, List.cons_append, List.nil_append]
      constructor
      · intro w
        cases w with
        | escaped _ w => obtain ⟨u, rfl, hu⟩ := (ih _).mp w; exact ⟨u, rfl, hu⟩
        | plain _ a _ _ _ => exact absurd rfl a
      · rintro ⟨u, rfl, hu⟩
        exact .escaped c ((ih _).mpr ⟨u, rfl, hu⟩)
    · have h' := h
      simp only [special, not_or] at h'
      simp only [h, ite_false, List.cons_append, List.nil_append]
      constructor
      · intro w
        generalize hq : (l.flatMap fun c => if special c then ['\\', c] else [c]) ++ p = q at w
        cases w with
        | escaped _ w => exact absurd rfl h'.1
        | one _ w => exact absurd rfl h'.2.1
        | any _ w => exact absurd rfl h'.2.2
        | plain _ _ _ _ w => obtain ⟨u, rfl, hu⟩ := (ih _).mp (hq ▸ w); exact ⟨u, rfl, hu⟩
      · rintro ⟨u, rfl, hu⟩
        exact .plain c h'.1 h'.2.1 h'.2.2 ((ih _).mpr ⟨u, rfl, hu⟩)

/-- As a pattern, the escaped text accepts that text and no other: its `_` and `%` are not wild cards. -/
theorem escape_like_accepts_itself (text : String) (t : List Char) :
    Like (factory.escape_like (α := α) text).toList t ↔ t = text.toList := by
  rw [escape_like_spec]
  have := like_escaped text.toList [] t
  rw [List.append_nil] at this
  rw [this]
  constructor
  · rintro ⟨u, rfl, hu⟩
    cases hu; simp
  · rintro rfl
    exact ⟨[], by simp, .nil⟩

/-- With `%` around it, the escaped text accepts exactly the texts that contain it. -/
theorem escape_like_between_percents (text : String) (t : List Char) :
    Like ('%' :: ((factory.escape_like (α := α) text).toList ++ ['%'])) t ↔ text.toList <:+: t := by
  rw [escape_like_spec]
  constructor
  · intro w
    generalize hq : (text.toList.flatMap fun c => if special c then ['\\', c] else [c]) ++ ['%'] = q at w
    cases w with
    | any u w =>
      obtain ⟨v, rfl, _⟩ := (like_escaped _ _ _).mp (hq ▸ w)
      exact ⟨u, v, by simp⟩
    | plain _ _ _ a _ => exact absurd rfl a
  · rintro ⟨u, v, rfl⟩
    rw [List.append_assoc]
    exact .any u ((like_escaped _ _ _).mpr ⟨v, rfl, by simpa using Like.any v .nil⟩)

end ProjModel.Gen.iso19111.insert.M2
