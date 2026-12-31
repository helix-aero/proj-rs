import ProjProofs.LemmasC
import ProjModel.Gen.bin.cct

/-! # `cct`: the options, the numbers and the columns of a line -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.U3Cct

open LotC

variable {α : Type} [Num α]

/-! ## Texts as lists of characters -/

theorem u3_cct_pChar (c : Char) (l : List Char) : Rs.pChar c l = match l with | d :: _ => if d = c then some 1 else none | [] => none := by
  unfold Rs.pChar
  cases l with
  | nil => rfl
  | cons d r => unfold Rs.pFn; by_cases h : d = c <;> simp [h]

theorem u3_cct_strip_char (s : String) (c : Char) : Rs.stripPrefix s (Rs.pChar c) = match s.toList with
    | d :: r => if d = c then some (String.ofList r) else none
    | [] => none := by
  unfold Rs.stripPrefix
  rw [u3_cct_pChar]
  cases h : s.toList with
  | nil => rfl
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_cct_starts_char (s : String) (c : Char) : Rs.startsWith s (Rs.pChar c) = true ↔ s.toList.head? = some c := by
  unfold Rs.startsWith
  rw [u3_cct_pChar]
  cases h : s.toList with
  | nil => simp
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_cct_starts (s q : String) : Rs.startsWith s (Rs.pStr q) = true ↔ ∃ t, s = q ++ t := by
  unfold Rs.startsWith Rs.pStr
  constructor
  · intro h
    by_cases g : q.toList.isPrefixOf s.toList = true
    · obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 g
      exact ⟨String.ofList t, by apply String.toList_inj.mp; rw [String.toList_append, String.toList_ofList, ht]⟩
    · rw [ite_eq_right g] at h; cases h
  · rintro ⟨t, rfl⟩
    rw [ite_eq_left]; · rfl
    rw [String.toList_append]; exact List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩

theorem u3_cct_strip_str (s q : String) (t : String) : Rs.stripPrefix s (Rs.pStr q) = some t ↔ s = q ++ t := by
  unfold Rs.stripPrefix Rs.pStr
  constructor
  · intro h
    by_cases g : q.toList.isPrefixOf s.toList = true
    · rw [ite_eq_left g] at h
      have h := Option.some.inj h
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 g
      rw [← hr, ← String.length_toList] at h; replace h : String.ofList (List.drop q.toList.length (q.toList ++ r)) = t := h; rw [List.drop_left] at h
      subst h
      apply String.toList_inj.mp; rw [String.toList_append, String.toList_ofList, hr]
    · rw [ite_eq_right g] at h; cases h
  · rintro rfl
    rw [ite_eq_left]
    · rw [Option.map_some, String.toList_append, ← String.length_toList, List.drop_left, String.ofList_toList]
    · rw [String.toList_append]; exact List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩

theorem u3_cct_locate_none (c : Char) (l : List Char) (h : c ∉ l) (k : Nat) : Rs.locate (Rs.pChar c) l k = none := by
  induction l generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_cct_pChar]
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_cct_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [ite_eq_right hd]
    exact ih (fun e => h (by simp [e])) _

theorem u3_cct_locate_some (c : Char) (a b : List Char) (h : c ∉ a) (k : Nat) : Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_cct_pChar]; simp
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_cct_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [List.cons_append, ite_eq_right hd]
    rw [ih (fun e => h (by simp [e]))]
    simp only [List.length_cons]
    congr 2; omega

theorem u3_cct_split_once_none (s : String) (c : Char) (h : c ∉ s.toList) : Rs.splitOnce s (Rs.pChar c) = none := by
  unfold Rs.splitOnce; rw [u3_cct_locate_none c _ h]; rfl

theorem u3_cct_split_once (a b : String) (c : Char) (h : c ∉ a.toList) : Rs.splitOnce (a ++ String.singleton c ++ b) (Rs.pChar c) = some (a, b) := by
  have e : (a ++ String.singleton c ++ b).toList = a.toList ++ c :: b.toList := by simp
  unfold Rs.splitOnce
  rw [e, u3_cct_locate_some c _ _ h]
  have d : List.drop (0 + a.toList.length + 1) (a.toList ++ c :: b.toList) = b.toList := by
    rw [show a.toList ++ c :: b.toList = (a.toList ++ [c]) ++ b.toList by simp]
    exact List.drop_left' (by simp)
  simp only [Option.map_some, zero_add] at d ⊢
  rw [d, List.take_left, String.ofList_toList, String.ofList_toList]

theorem u3_cct_first (c : Char) (l : List Char) (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a := by
  induction l with
  | nil => cases h
  | cons d r ih =>
    by_cases q : c = d
    · exact ⟨[], r, by simp [q], by simp⟩
    · obtain ⟨a, b, e, n⟩ := ih (by simpa [q] using h)
      exact ⟨d :: a, b, by simp [e], by simp [q, n]⟩

theorem u3_cct_contains_char (s : String) (c : Char) : Rs.contains s (Rs.pChar c) = true ↔ c ∈ s.toList := by
  unfold Rs.contains
  constructor
  · intro h; by_contra g; rw [u3_cct_locate_none c _ g] at h; cases h
  · intro h
    obtain ⟨a, b, e, n⟩ := u3_cct_first _ _ h
    rw [e, u3_cct_locate_some c _ _ n]; rfl

/-! ## Numbers in base ten -/

theorem u3_cct_nat_text (n : Nat) : toString (n : Int) = String.ofList (Nat.toDigits 10 n) := rfl

theorem u3_cct_digit (c : Char) : Rs.isDigit (Rs.cp c) = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Rs.isDigit Rs.cp
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem u3_cct_toDigits (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, Rs.isDigit (Rs.cp c) = true := by
  intro c hc
  have h := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
  unfold Char.isDigit at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact (u3_cct_digit c).2 ⟨UInt32.le_iff_toNat_le.mp h.1, UInt32.le_iff_toNat_le.mp h.2⟩

theorem u3_cct_digits (n : Nat) : Rs.digits (Nat.toDigits 10 n) = some n := by
  unfold Rs.digits
  have a : (Nat.toDigits 10 n).all (fun c => Rs.isDigit (Rs.cp c)) = true := List.all_eq_true.mpr (u3_cct_toDigits n)
  have e : (Nat.toDigits 10 n).isEmpty = false := by
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    cases h : Nat.toDigits 10 n with
    | nil => rw [h] at this; simp at this
    | cons a b => rfl
  rw [a, e, ite_eq_right (by decide)]
  have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by omega) (by omega)
  rw [Nat.ofDigitChars_eq_foldl] at this
  exact congrArg some this

theorem u3_cct_parse_nat (lo hi : Int) (n : Nat) (h1 : lo ≤ n) (h2 : (n : Int) ≤ hi) : Rs.parseInt lo hi (toString (n : Int)) = .ok (n : Int) := by
  rw [u3_cct_nat_text]
  unfold Rs.parseInt
  rw [String.toList_ofList]
  have d := u3_cct_digits n
  cases q : Nat.toDigits 10 n with
  | nil => rw [q] at d; cases d
  | cons c r =>
    have hc := (u3_cct_digit c).1 (u3_cct_toDigits n c (by rw [q]; simp))
    have n1 : c ≠ '+' := by rintro rfl; revert hc; decide
    have n2 : c ≠ '-' := by rintro rfl; revert hc; decide
    split
    · rename_i e; exact absurd (List.cons.inj e).1 n1
    · rename_i e; exact absurd (List.cons.inj e).1 n2
    · rw [← q, d]
      exact ite_eq_left ⟨h1, h2⟩

/-- The text of an integer is read back as it. -/
theorem u3_cct_parse_int (lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) : Rs.parseInt lo hi (toString x) = .ok x := by
  cases x with
  | ofNat n => exact u3_cct_parse_nat lo hi n h1 h2
  | negSucc m =>
    have t : toString (Int.negSucc m) = String.ofList ('-' :: Nat.toDigits 10 (m + 1)) := by
      apply String.toList_inj.mp
      rw [String.toList_ofList]
      show (("-" : String) ++ String.ofList (Nat.toDigits 10 (m + 1))).toList = _
      rw [String.toList_append, String.toList_ofList]
      simp
    rw [t]
    unfold Rs.parseInt
    rw [String.toList_ofList]
    have d := u3_cct_digits (m + 1)
    have l0 : lo < 0 := by omega
    simp only [d, l0, ite_true]
    exact ite_eq_left ⟨h1, h2⟩

/-! ## The ends of a text -/

theorem u3_cct_strip_end (s : String) (c : Char) : Rs.stripSuffix s (Rs.pChar c) = if s.toList.getLast? = some c then some (String.ofList s.toList.dropLast) else none := by
  unfold Rs.stripSuffix
  have key : ∀ k, (Rs.pChar c (s.toList.drop k) == some (s.length - k)) = true ↔ k + 1 = s.toList.length ∧ s.toList.getLast? = some c := by
    intro k
    rw [u3_cct_pChar, ← String.length_toList]
    generalize s.toList = l
    constructor
    · intro h
      rw [beq_iff_eq] at h
      cases q : l.drop k with
      | nil => rw [q] at h; cases h
      | cons d r =>
        rw [q] at h
        dsimp only at h
        by_cases g : d = c
        · rw [ite_eq_left g] at h
          have h := Option.some.inj h
          have hl := congrArg List.length q
          rw [List.length_drop, List.length_cons] at hl
          have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hr g
          refine ⟨by omega, ?_⟩
          rw [← List.take_append_drop k l, q]; simp
        · rw [ite_eq_right g] at h; cases h
    · rintro ⟨h1, h2⟩
      have : l ≠ [] := by rintro rfl; cases h2
      have e : l = l.dropLast ++ [c] := by
        rw [List.getLast?_eq_getLast_of_ne_nil this] at h2
        rw [← Option.some.inj h2]; exact (List.dropLast_append_getLast this).symm
      have hk : k = l.dropLast.length := by rw [List.length_dropLast]; omega
      have : l.drop k = [c] := by rw [e, hk]; simp
      rw [this, ← h1]; simp
  by_cases h : s.toList.getLast? = some c
  · rw [ite_eq_left h]
    have hn : s.toList ≠ [] := by intro e; rw [e] at h; cases h
    have hp := List.length_pos_iff.mpr hn
    have : (List.range (s.length + 1)).find? (fun k => Rs.pChar c (s.toList.drop k) == some (s.length - k)) = some (s.toList.length - 1) := by
      rw [List.find?_range_eq_some]
      refine ⟨(key _).2 ⟨by omega, h⟩, by rw [List.mem_range, ← String.length_toList]; omega, ?_⟩
      intro j hj
      have := (key j).not.2 (fun e => by omega)
      simpa using this
    rw [this, Option.map_some, ← List.dropLast_eq_take]
  · rw [ite_eq_right h]
    have : (List.range (s.length + 1)).find? (fun k => Rs.pChar c (s.toList.drop k) == some (s.length - k)) = none := by
      rw [List.find?_eq_none]
      intro k _ e
      exact h ((key k).1 e).2
    rw [this]; rfl

/-- The characters `c` at the end are taken away, all of them. -/
theorem u3_cct_trim_end (s : String) (c : Char) : (Rs.trimEndMatches s (Rs.pChar c)).toList = (s.toList.reverse.dropWhile (· == c)).reverse := by
  unfold Rs.trimEndMatches
  have g : ∀ n (s : String), s.length ≤ n → (Rs.trimEndMatches.go (Rs.pChar c) n s).toList = (s.toList.reverse.dropWhile (· == c)).reverse := by
    intro n
    induction n with
    | zero =>
      intro s h
      rw [← String.length_toList] at h
      have : s.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
      unfold Rs.trimEndMatches.go; rw [this]; rfl
    | succ n ih =>
      intro s h
      unfold Rs.trimEndMatches.go
      rw [u3_cct_strip_end]
      rcases List.eq_nil_or_concat s.toList with e | ⟨l, d, e⟩
      · rw [e]; simp only [List.getLast?_nil, reduceCtorEq, ite_false]; rw [e]; rfl
      · rw [e]
        by_cases q : d = c
        · subst q
          have hl : s.length = l.length + 1 := by rw [← String.length_toList, e]; simp
          simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, ite_true, List.dropLast_concat, String.length_ofList]
          rw [ite_eq_left (by omega), ih _ (by rw [String.length_ofList]; omega), String.toList_ofList]
          simp
        · simp [q, e]
  exact g _ s le_rfl

/-! ## Texts as bytes -/

theorem u3_cct_bytes (s : String) : (Rs.bytes s).toList = s.toList.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int) := by
  have e : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    exact String.toByteArray_ofList
  unfold Rs.bytes
  rw [e, Array.toList_map]
  simp [List.utf8Encode, List.map_flatMap]

theorem u3_cct_byte (c : Char) (h : c.toNat < 128) : (String.utf8EncodeChar c).map (fun b => (b.toNat : Int)) = [Rs.cp c] ∧ c.utf8Size = 1 := by
  have v : c.val.toNat = c.toNat := rfl
  constructor
  · unfold String.utf8EncodeChar
    simp only [v, show c.toNat ≤ 127 by omega, ite_true, List.map_cons, List.map_nil, Rs.cp]
    simp; omega
  · unfold Char.utf8Size
    rw [ite_eq_left]
    rw [UInt32.le_iff_toNat_le, v]; exact (by omega : c.toNat ≤ 127)

theorem u3_cct_byte_big (c : Char) (h : ¬ c.toNat < 128) : ∃ b r, (String.utf8EncodeChar c).map (fun b => (b.toNat : Int)) = b :: r ∧ 128 ≤ b := by
  have v : c.val.toNat = c.toNat := rfl
  unfold String.utf8EncodeChar
  simp only [v]
  split_ifs with h1 h2 h3
  · exact absurd h1 (by omega)
  all_goals
    refine ⟨_, _, rfl, ?_⟩
    dsimp only
    rw [UInt8.toNat_ofNat']
    omega

theorem u3_cct_ascii_flat (a : List Char) (h : ∀ c ∈ a, c.toNat < 128) : (a.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int)) = a.map Rs.cp := by
  induction a with
  | nil => rfl
  | cons c r ih => rw [List.flatMap_cons, (u3_cct_byte c (h c (by simp))).1, ih fun d hd => h d (by simp [hd])]; rfl

theorem u3_cct_ascii_size (a : List Char) (h : ∀ c ∈ a, c.toNat < 128) : Rs.bytesOf a = a.length := by
  induction a with
  | nil => rfl
  | cons c r ih =>
    have := ih fun d hd => h d (by simp [hd])
    unfold Rs.bytesOf at this ⊢
    rw [List.map_cons, List.sum_cons, this, (u3_cct_byte c (h c (by simp))).2, List.length_cons]; omega

/-- The byte after `a` characters of one byte each. -/
theorem u3_cct_at (s : String) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) (k : Int) (hk : k = a.length) :
    Rs.getO (Rs.bytes s) k = r.head?.bind fun c => ((String.utf8EncodeChar c).map fun b => (b.toNat : Int)).head? := by
  subst hk
  unfold Rs.getO
  rw [← Array.getElem?_toList, u3_cct_bytes, e, List.flatMap_append, u3_cct_ascii_flat a h, Int.toNat_natCast, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.sub_self]
  cases r with
  | nil => rfl
  | cons c t =>
    rw [List.flatMap_cons, List.head?_cons, Option.bind_some]
    by_cases q : c.toNat < 128
    · rw [(u3_cct_byte c q).1]; rfl
    · obtain ⟨b, l, hb, -⟩ := u3_cct_byte_big c q
      rw [hb]; rfl

theorem u3_cct_at_is (s : String) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) (k : Int) (hk : k = a.length) (d : Char) (hd : d.toNat < 128) :
    Rs.getO (Rs.bytes s) k = some (Rs.cp d) ↔ r.head? = some d := by
  rw [u3_cct_at s a r e h k hk]
  cases r with
  | nil => simp
  | cons c t =>
    rw [List.head?_cons, Option.bind_some]
    by_cases q : c.toNat < 128
    · rw [(u3_cct_byte c q).1]
      simp only [List.head?_cons, Option.some.injEq, Rs.cp]
      constructor
      · intro g; exact Char.toNat_inj.1 (by exact_mod_cast g)
      · rintro rfl; rfl
    · obtain ⟨b, l, hb, big⟩ := u3_cct_byte_big c q
      rw [hb]
      simp only [List.head?_cons, Option.some.injEq, Rs.cp]
      constructor
      · intro g; omega
      · rintro rfl; exact absurd hd q

theorem u3_cct_at_digit (s : String) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) (k : Int) (hk : k = a.length) :
    (Option.map (fun x => Rs.isDigit x) (Rs.getO (Rs.bytes s) k)).getD false = (Option.map (fun c => Rs.isDigit (Rs.cp c)) r.head?).getD false := by
  rw [u3_cct_at s a r e h k hk]
  cases r with
  | nil => rfl
  | cons c t =>
    rw [List.head?_cons, Option.bind_some]
    by_cases q : c.toNat < 128
    · rw [(u3_cct_byte c q).1]; rfl
    · obtain ⟨b, l, hb, big⟩ := u3_cct_byte_big c q
      rw [hb]
      have e1 : Rs.isDigit b = false := by rw [Bool.eq_false_iff]; intro g; unfold Rs.isDigit at g; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at g; omega
      have e2 : Rs.isDigit (Rs.cp c) = false := by rw [Bool.eq_false_iff]; intro g; have := (u3_cct_digit c).1 g; omega
      simp [e1, e2]

theorem u3_cct_size (s : String) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) :
    ((a.length : Int) + 1 = Int.ofNat (Rs.bytes s).size) ↔ ∃ c, r = [c] ∧ c.toNat < 128 := by
  have sz : (Rs.bytes s).size = a.length + (r.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int)).length := by
    rw [← Array.length_toList, u3_cct_bytes, e, List.flatMap_append, u3_cct_ascii_flat a h, List.length_append, List.length_map]
  rw [sz]
  have pos : ∀ c : Char, 1 ≤ ((String.utf8EncodeChar c).map fun b => (b.toNat : Int)).length ∧ (((String.utf8EncodeChar c).map fun b => (b.toNat : Int)).length = 1 → c.toNat < 128) := by
    intro c
    unfold String.utf8EncodeChar
    simp only [show c.val.toNat = c.toNat from rfl]
    split_ifs with h1 h2 h3
    · exact ⟨by simp, fun _ => by omega⟩
    all_goals exact ⟨by simp, fun g => by simp at g⟩
  constructor
  · intro g
    have g : (r.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int)).length = 1 := by
      simp only [Int.ofNat_eq_natCast] at g; omega
    cases r with
    | nil => cases g
    | cons c t =>
      rw [List.flatMap_cons, List.length_append] at g
      have p := pos c
      cases t with
      | nil => exact ⟨c, rfl, p.2 (by simpa using g)⟩
      | cons d t =>
        rw [List.flatMap_cons, List.length_append] at g
        have := pos d; omega
  · rintro ⟨c, rfl, hc⟩
    rw [u3_cct_ascii_flat [c] (by simpa using hc)]
    simp

theorem u3_cct_takeBytes (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem u3_cct_slen (s : String) : Rs.slen s = Rs.bytesOf s.toList := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  generalize s.toList = l
  simp only [Rs.slen, Rs.bytesOf]
  congr 1
  induction l with
  | nil => rfl
  | cons c r ih => rw [List.map_cons, List.sum_cons, ← ih, String.ofList_cons]; simp

/-- The bytes from the end of `a` to the end of `b`. -/
theorem u3_cct_getStr (s : String) (a b r : List Char) (e : s.toList = a ++ b ++ r) (lo hi : Int) (h1 : lo = Rs.bytesOf a) (h2 : hi = Rs.bytesOf (a ++ b)) :
    Rs.getStr s lo hi = some (String.ofList b) := by
  have le : Rs.bytesOf a ≤ Rs.bytesOf (a ++ b) := by unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; omega
  subst h1 h2
  unfold Rs.getStr
  rw [ite_eq_right (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega), Int.toNat_natCast, Int.toNat_natCast, e, u3_cct_takeBytes]
  rw [List.append_assoc, u3_cct_takeBytes]
  simp

theorem u3_cct_front (f : Char → Bool) (n : Nat) (l : List Char) (h : l.length ≤ n) : Rs.stripFront (Rs.pFn f) n l = l.dropWhile f := by
  induction n generalizing l with
  | zero => have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons c r =>
      unfold Rs.stripFront Rs.pFn
      by_cases q : f c = true
      · simp only [q, ite_true, List.dropWhile_cons, List.drop_succ_cons, List.drop_zero]
        exact ih r (by simp at h; omega)
      · simp [q]

theorem u3_cct_trim_front (s : String) (f : Char → Bool) : Rs.trimStartMatches s (Rs.pFn f) = String.ofList (s.toList.dropWhile f) := by
  unfold Rs.trimStartMatches
  rw [u3_cct_front f _ _ (by rw [String.length_toList])]

/-! ## The columns of a line -/

/-- The line from its field number `n` on: the blanks, then a field and its blanks for each one before it; the whole line for 0. -/
def u3_from : Nat → List Char → List Char
  | 0, l => l
  | 1, l => l.dropWhile Rs.isWs
  | n + 2, l => u3_from (n + 1) ((l.dropWhile Rs.isWs).dropWhile fun c => !Rs.isWs c)

theorem u3_from_nil : ∀ n, u3_from n [] = []
  | 0 => rfl
  | 1 => rfl
  | n + 2 => u3_from_nil (n + 1)

/-- `column` gives the line from its field `number` on, whole to its end; from 0 or less, the whole line. -/
theorem u3_column (line : String) (number : Int) : Gen.bin.cct.column (α := α) line number = String.ofList (u3_from number.toNat line.toList) := by
  have g : ∀ (n k : Nat) (s : String), Id.run (forIn (Rs.rangeI k (k + n : Nat)) s fun passed (r : String) =>
      (if r.isEmpty = true then ForInStep.done r else if passed + 1 < ((k + n : Nat) : Int) then ForInStep.yield (Rs.trimStartMatches (Rs.trimStart r) (Rs.pFn fun letter => !Rs.isWs letter))
        else ForInStep.yield (Rs.trimStart r) : Id (ForInStep String))) = String.ofList (u3_from n s.toList) := by
    intro n
    induction n with
    | zero => intro k s; rw [rangeI_nil _ _ (by omega)]; exact String.ofList_toList.symm
    | succ n ih =>
      intro k s
      rw [rangeI_cons _ _ (by omega), ← Array.forIn_toList, Array.toList_append, List.cons_append, List.nil_append, List.forIn_cons]
      by_cases empty : s.isEmpty = true
      · rw [ite_eq_left empty]
        obtain rfl := String.isEmpty_iff.1 empty
        rw [show "".toList = [] from rfl, u3_from_nil]
        rfl
      rw [ite_eq_right empty]
      cases n with
      | zero =>
        rw [ite_eq_right (by omega)]
        rw [rangeI_nil _ _ (by omega)]
        show Rs.trimStart s = _
        unfold Rs.trimStart u3_from Rs.dropWs; rfl
      | succ n =>
        rw [ite_eq_left (by omega)]
        have := ih (k + 1) (Rs.trimStartMatches (Rs.trimStart s) (Rs.pFn fun letter => !Rs.isWs letter))
        rw [← Array.forIn_toList, show k + 1 + (n + 1) = k + (n + 1 + 1) by omega, show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega] at this
        refine Eq.trans this ?_
        rw [u3_cct_trim_front, String.toList_ofList]
        unfold Rs.trimStart Rs.dropWs
        rw [String.toList_ofList]
        rfl
  unfold Gen.bin.cct.column
  dsimp only [id_pure, id_run]
  have e : Rs.rangeI 0 number = Rs.rangeI (0 : Nat) (0 + number.toNat : Nat) := by unfold Rs.rangeI; congr 2; omega
  by_cases h : 0 ≤ number
  · have := g number.toNat 0 line
    rw [show ((0 + number.toNat : Nat) : Int) = number by omega] at this
    exact this
  · rw [rangeI_nil _ _ (by omega), show number.toNat = 0 by omega]
    exact String.ofList_toList.symm

/-- What `column` gives is the end of the line, untouched. -/
theorem u3_column_suffix (line : String) (number : Int) : ∃ front, line = front ++ Gen.bin.cct.column (α := α) line number := by
  have g : ∀ (n : Nat) (l : List Char), ∃ a, l = a ++ u3_from n l := by
    intro n
    induction n with
    | zero => intro l; exact ⟨[], rfl⟩
    | succ n ih =>
      intro l
      cases n with
      | zero => exact ⟨l.takeWhile Rs.isWs, (List.takeWhile_append_dropWhile).symm⟩
      | succ n =>
        obtain ⟨a, ha⟩ := ih ((l.dropWhile Rs.isWs).dropWhile fun c => !Rs.isWs c)
        refine ⟨l.takeWhile Rs.isWs ++ ((l.dropWhile Rs.isWs).takeWhile fun c => !Rs.isWs c) ++ a, ?_⟩
        show l = _ ++ u3_from (n + 1) _
        rw [List.append_assoc, ← ha, List.append_assoc, List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]
  obtain ⟨a, ha⟩ := g number.toNat line.toList
  refine ⟨String.ofList a, ?_⟩
  rw [u3_column]
  apply String.toList_inj.mp
  rw [String.toList_append, String.toList_ofList, String.toList_ofList]
  exact ha

/-! ## The number at the front of a field -/

/-- The text of the number: `text` is what is left, `number` what is taken, `kept` the part of it that ends on a digit, or on a point after a digit. The three marks are: a digit was seen, the point was, the exponent was. -/
def u3_scan : (text number kept : List Char) → (digits point exponent : Bool) → List Char
  | [], _, kept, _, _, _ => kept
  | c :: text, number, kept, digits, point, exponent =>
    if Rs.isDigit (Rs.cp c) = true then u3_scan text (number ++ [c]) (number ++ [c]) true point exponent
    else if (c = '+' ∨ c = '-') ∧ (number = [] ∨ number.getLast? = some 'e' ∨ number.getLast? = some 'E') then u3_scan text (number ++ [c]) kept digits point exponent
    else if c = '.' ∧ point = false ∧ exponent = false then u3_scan text (number ++ [c]) (if digits = true then number ++ [c] else kept) digits true exponent
    else if (c = 'e' ∨ c = 'E') ∧ digits = true ∧ exponent = false then u3_scan text (number ++ [c]) kept digits point true
    else if c = '_' ∧ digits = true then u3_scan text number kept digits point exponent
    else kept

theorem u3_cct_ends (s : String) : Rs.endsWith s (Rs.pAny #['e', 'E']) = true ↔ s.toList.getLast? = some 'e' ∨ s.toList.getLast? = some 'E' := by
  unfold Rs.endsWith
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [beq_iff_eq] at h
    unfold Rs.pAny Rs.pFn at h
    rw [← String.length_toList] at h
    generalize s.toList = l at *
    cases q : l.drop k with
    | nil => rw [q] at h; cases h
    | cons c r =>
      rw [q] at h
      dsimp only at h
      by_cases g : (#['e', 'E'] : Array Char).contains c = true
      · rw [ite_eq_left g] at h
        have h := Option.some.inj h
        have hl := congrArg List.length q
        rw [List.length_drop, List.length_cons] at hl
        have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hr
        have : l.getLast? = some c := by rw [← List.take_append_drop k l, q]; simp
        rw [this]
        simpa using g
      · rw [ite_eq_right g] at h; cases h
  · intro h
    obtain ⟨c, hc, g⟩ : ∃ c, s.toList.getLast? = some c ∧ (#['e', 'E'] : Array Char).contains c = true := by
      rcases h with h | h
      · exact ⟨_, h, by simp⟩
      · exact ⟨_, h, by simp⟩
    have hn : s.toList ≠ [] := by intro e; rw [e] at hc; cases hc
    have hp := List.length_pos_iff.mpr hn
    refine ⟨s.toList.length - 1, by rw [List.mem_range, ← String.length_toList]; omega, ?_⟩
    have e : s.toList = s.toList.dropLast ++ [c] := by
      rw [List.getLast?_eq_getLast_of_ne_nil hn] at hc
      rw [← Option.some.inj hc]; exact (List.dropLast_append_getLast hn).symm
    have : s.toList.drop (s.toList.length - 1) = [c] := by
      have : s.toList.length - 1 = s.toList.dropLast.length := by rw [List.length_dropLast]
      rw [this]; conv_lhs => rw [e]
      simp
    rw [this, ← String.length_toList]
    unfold Rs.pAny Rs.pFn
    dsimp only
    rw [ite_eq_left g, beq_iff_eq]
    congr 1; omega

theorem u3_cct_push (n : List Char) (c : Char) (h : ∀ d ∈ n, d.toNat < 128) (hc : c.toNat < 128) :
    (String.ofList n).push c = String.ofList (n ++ [c]) ∧ Rs.slen (String.ofList (n ++ [c])) = ((n ++ [c]).length : Int) ∧ ∀ d ∈ n ++ [c], d.toNat < 128 := by
  have a : ∀ d ∈ n ++ [c], d.toNat < 128 := by
    intro d hd
    rcases List.mem_append.mp hd with g | g
    · exact h d g
    · rw [List.mem_singleton.mp g]; exact hc
  refine ⟨by apply String.toList_inj.mp; simp, ?_, a⟩
  rw [u3_cct_slen, String.toList_ofList, u3_cct_ascii_size _ a]

theorem u3_cct_nine (c : Char) : ('0' ≤ c ∧ c ≤ '9') ↔ Rs.isDigit (Rs.cp c) = true := by
  rw [u3_cct_digit]
  exact and_congr (Iff.trans Char.le_def UInt32.le_iff_toNat_le) (Iff.trans Char.le_def UInt32.le_iff_toNat_le)

/-- The text up to the end that the loop keeps. -/
def u3_cct_cut (s : String × Int × Bool × Bool × Bool) : String := if s.2.1 < Rs.slen s.1 then Rs.sliceStr s.1 0 s.2.1 else s.1

/-- The number a text begins with, after its blanks: not a number for `nan`, whatever the case and what follows; else the number that the text kept by `u3_scan` writes, and nothing when this text writes none. -/
theorem u3_leading_number (text : String) :
    Gen.bin.cct.leading_number (α := α) text =
      if ((Rs.getStr (Rs.trimStart text) 0 3).map fun word => Rs.eqIgnoreCase word "nan") = some true then some Num.nan
      else (Rs.parseF (String.ofList (u3_scan (text.toList.dropWhile Rs.isWs) [] [] false false false)) : Except Unit α).toOption := by
  have main : ∀ (l n k : List Char) (d p e : Bool) (f : Char → String × Int × Bool × Bool × Bool → Id (ForInStep (String × Int × Bool × Bool × Bool))),
      (∀ c s, f c s = if Rs.isDigit (Rs.cp c) = true then .yield (s.1.push c, Rs.slen (s.1.push c), true, s.2.2.2.1, s.2.2.2.2)
        else if (c = '+' ∨ c = '-') ∧ (s.1.isEmpty = true ∨ Rs.endsWith s.1 (Rs.pAny #['e', 'E']) = true) then .yield (s.1.push c, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)
        else if c = '.' ∧ s.2.2.2.1 = false ∧ s.2.2.2.2 = false then .yield (s.1.push c, if s.2.2.1 = true then Rs.slen (s.1.push c) else s.2.1, s.2.2.1, true, s.2.2.2.2)
        else if (c = 'e' ∨ c = 'E') ∧ s.2.2.1 = true ∧ s.2.2.2.2 = false then .yield (s.1.push c, s.2.1, s.2.2.1, s.2.2.2.1, true)
        else if c = '_' ∧ s.2.2.1 = true then .yield s
        else .done s) →
      (∀ c ∈ n, c.toNat < 128) → (∃ r, n = k ++ r) →
      u3_cct_cut (Id.run (forIn l (String.ofList n, (k.length : Int), d, p, e) f)) = String.ofList (u3_scan l n k d p e) := by
    intro l
    induction l with
    | nil =>
      rintro n k d p e f - hn ⟨r, rfl⟩
      show (if (k.length : Int) < Rs.slen (String.ofList (k ++ r)) then Rs.sliceStr (String.ofList (k ++ r)) 0 k.length else String.ofList (k ++ r)) = String.ofList k
      have hk : ∀ c ∈ k, c.toNat < 128 := fun c hc => hn c (List.mem_append_left _ hc)
      rw [u3_cct_slen, String.toList_ofList, u3_cct_ascii_size _ hn]
      by_cases g : r = []
      · subst g; simp
      · have := List.length_pos_iff.mpr g
        rw [ite_eq_left (by rw [List.length_append]; push_cast; omega)]
        unfold Rs.sliceStr
        rw [u3_cct_getStr (String.ofList (k ++ r)) [] k r (by simp) 0 k.length rfl (by rw [List.nil_append, u3_cct_ascii_size _ hk])]
        rfl
    | cons c l ih =>
      intro n k d p e f hf hn hk
      rw [List.forIn_cons, hf]
      have emp : (String.ofList n).isEmpty = true ↔ n = [] := by
        rw [String.isEmpty_iff]
        exact ⟨fun h => by simpa using congrArg String.toList h, fun h => by subst h; rfl⟩
      unfold u3_scan
      dsimp only
      by_cases c1 : Rs.isDigit (Rs.cp c) = true
      · rw [ite_eq_left c1, ite_eq_left c1]
        have hc := (u3_cct_digit c).1 c1
        obtain ⟨p1, p2, p3⟩ := u3_cct_push n c hn (by omega)
        rw [p1, p2]
        exact ih _ _ _ _ _ f hf p3 ⟨[], by simp⟩
      rw [ite_eq_right c1, ite_eq_right c1]
      have ap : ∃ r, n ++ [c] = k ++ r := by obtain ⟨r, rfl⟩ := hk; exact ⟨r ++ [c], by simp⟩
      by_cases c2 : (c = '+' ∨ c = '-') ∧ (n = [] ∨ n.getLast? = some 'e' ∨ n.getLast? = some 'E')
      · rw [ite_eq_left c2, ite_eq_left ⟨c2.1, c2.2.imp emp.2 (fun h => (u3_cct_ends _).2 (by rwa [String.toList_ofList]))⟩]
        obtain ⟨p1, p2, p3⟩ := u3_cct_push n c hn (by rcases c2.1 with rfl | rfl <;> decide)
        rw [p1]
        exact ih _ _ _ _ _ f hf p3 ap
      rw [ite_eq_right c2, ite_eq_right (fun h => c2 ⟨h.1, h.2.imp emp.1 (fun h => by have := (u3_cct_ends _).1 h; rwa [String.toList_ofList] at this)⟩)]
      by_cases c3 : c = '.' ∧ p = false ∧ e = false
      · rw [ite_eq_left c3, ite_eq_left c3]
        obtain ⟨p1, p2, p3⟩ := u3_cct_push n c hn (by rw [c3.1]; decide)
        rw [p1, p2]
        by_cases g : d = true
        · rw [ite_eq_left g, ite_eq_left g]
          exact ih _ _ _ _ _ f hf p3 ⟨[], by simp⟩
        · rw [ite_eq_right g, ite_eq_right g]
          exact ih _ _ _ _ _ f hf p3 ap
      rw [ite_eq_right c3, ite_eq_right c3]
      by_cases c4 : (c = 'e' ∨ c = 'E') ∧ d = true ∧ e = false
      · rw [ite_eq_left c4, ite_eq_left c4]
        obtain ⟨p1, p2, p3⟩ := u3_cct_push n c hn (by rcases c4.1 with rfl | rfl <;> decide)
        rw [p1]
        exact ih _ _ _ _ _ f hf p3 ap
      rw [ite_eq_right c4, ite_eq_right c4]
      by_cases c5 : c = '_' ∧ d = true
      · rw [ite_eq_left c5, ite_eq_left c5]
        exact ih _ _ _ _ _ f hf hn hk
      rw [ite_eq_right c5, ite_eq_right c5]
      obtain ⟨r, rfl⟩ := hk
      show (if (k.length : Int) < Rs.slen (String.ofList (k ++ r)) then Rs.sliceStr (String.ofList (k ++ r)) 0 k.length else String.ofList (k ++ r)) = String.ofList k
      have hk : ∀ c ∈ k, c.toNat < 128 := fun c hc => hn c (List.mem_append_left _ hc)
      rw [u3_cct_slen, String.toList_ofList, u3_cct_ascii_size _ hn]
      by_cases g : r = []
      · subst g; simp
      · have := List.length_pos_iff.mpr g
        rw [ite_eq_left (by rw [List.length_append]; push_cast; omega)]
        unfold Rs.sliceStr
        rw [u3_cct_getStr (String.ofList (k ++ r)) [] k r (by simp) 0 k.length rfl (by rw [List.nil_append, u3_cct_ascii_size _ hk])]
        rfl
  unfold Gen.bin.cct.leading_number
  dsimp only [id_pure, id_run]
  have e0 : ((Rs.getStr (Rs.trimStart text) 0 3).map fun word => Rs.eqIgnoreCase word "nan").getD false = true ↔ ((Rs.getStr (Rs.trimStart text) 0 3).map fun word => Rs.eqIgnoreCase word "nan") = some true := by
    cases ((Rs.getStr (Rs.trimStart text) 0 3).map fun word => Rs.eqIgnoreCase word "nan") <;> simp
  by_cases h : ((Rs.getStr (Rs.trimStart text) 0 3).map fun word => Rs.eqIgnoreCase word "nan") = some true
  · rw [ite_eq_left h, ite_eq_left (e0.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun g => h (e0.1 g))]
    have t : Rs.chars (Rs.trimStart text) = (text.toList.dropWhile Rs.isWs).toArray := by unfold Rs.chars Rs.trimStart Rs.dropWs; rw [String.toList_ofList]
    rw [t, id_bind, ← Array.forIn_toList]
    refine congrArg (fun s => (Rs.parseF s : Except Unit α).toOption) (main _ [] [] false false false _ ?_ (by simp) ⟨[], rfl⟩)
    intro c s
    obtain ⟨n, en, d, p, e⟩ := s
    by_cases c1 : Rs.isDigit (Rs.cp c) = true
    · rw [ite_eq_left c1, ite_eq_left ((u3_cct_nine c).2 c1), ite_eq_left (Or.inl c1)]
    rw [ite_eq_right c1, ite_eq_right (fun g => c1 ((u3_cct_nine c).1 g))]
    by_cases k1 : c = '+'
    · subst k1; simp [show Rs.isDigit (Rs.cp '+') = false from by decide]
    by_cases k2 : c = '-'
    · subst k2; simp [show Rs.isDigit (Rs.cp '-') = false from by decide]
    by_cases k3 : c = '.'
    · subst k3; cases p <;> cases e <;> cases d <;> simp [show Rs.isDigit (Rs.cp '.') = false from by decide]
    by_cases k4 : c = 'e'
    · subst k4; simp [show Rs.isDigit (Rs.cp 'e') = false from by decide]
    by_cases k5 : c = 'E'
    · subst k5; simp [show Rs.isDigit (Rs.cp 'E') = false from by decide]
    by_cases k6 : c = '_'
    · subst k6; simp
    · simp only [k1, k2, k3, k4, k5, k6, or_self, false_and, ite_false]

end ProjModel.U3Cct
