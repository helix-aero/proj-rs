import ProjProofs.LemmasC
import ProjModel.Gen.bin.dms

/-! # The numbers, the angles and the names of the command lines -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.U3Dms

open LotC

variable {α : Type} [Num α]

/-! ## Texts as lists of characters -/

theorem u3_dms_pChar (c : Char) (l : List Char) : Rs.pChar c l = match l with | d :: _ => if d = c then some 1 else none | [] => none := by
  unfold Rs.pChar
  cases l with
  | nil => rfl
  | cons d r => unfold Rs.pFn; by_cases h : d = c <;> simp [h]

theorem u3_dms_strip_char (s : String) (c : Char) : Rs.stripPrefix s (Rs.pChar c) = match s.toList with
    | d :: r => if d = c then some (String.ofList r) else none
    | [] => none := by
  unfold Rs.stripPrefix
  rw [u3_dms_pChar]
  cases h : s.toList with
  | nil => rfl
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_dms_starts_char (s : String) (c : Char) : Rs.startsWith s (Rs.pChar c) = true ↔ s.toList.head? = some c := by
  unfold Rs.startsWith
  rw [u3_dms_pChar]
  cases h : s.toList with
  | nil => simp
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_dms_starts (s q : String) : Rs.startsWith s (Rs.pStr q) = true ↔ ∃ t, s = q ++ t := by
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

theorem u3_dms_strip_str (s q : String) (t : String) : Rs.stripPrefix s (Rs.pStr q) = some t ↔ s = q ++ t := by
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

theorem u3_dms_locate_none (c : Char) (l : List Char) (h : c ∉ l) (k : Nat) : Rs.locate (Rs.pChar c) l k = none := by
  induction l generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_dms_pChar]
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_dms_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [ite_eq_right hd]
    exact ih (fun e => h (by simp [e])) _

theorem u3_dms_locate_some (c : Char) (a b : List Char) (h : c ∉ a) (k : Nat) : Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_dms_pChar]; simp
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_dms_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [List.cons_append, ite_eq_right hd]
    rw [ih (fun e => h (by simp [e]))]
    simp only [List.length_cons]
    congr 2; omega

theorem u3_dms_split_once_none (s : String) (c : Char) (h : c ∉ s.toList) : Rs.splitOnce s (Rs.pChar c) = none := by
  unfold Rs.splitOnce; rw [u3_dms_locate_none c _ h]; rfl

theorem u3_dms_split_once (a b : String) (c : Char) (h : c ∉ a.toList) : Rs.splitOnce (a ++ String.singleton c ++ b) (Rs.pChar c) = some (a, b) := by
  have e : (a ++ String.singleton c ++ b).toList = a.toList ++ c :: b.toList := by simp
  unfold Rs.splitOnce
  rw [e, u3_dms_locate_some c _ _ h]
  have d : List.drop (0 + a.toList.length + 1) (a.toList ++ c :: b.toList) = b.toList := by
    rw [show a.toList ++ c :: b.toList = (a.toList ++ [c]) ++ b.toList by simp]
    exact List.drop_left' (by simp)
  simp only [Option.map_some, zero_add] at d ⊢
  rw [d, List.take_left, String.ofList_toList, String.ofList_toList]

theorem u3_dms_first (c : Char) (l : List Char) (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a := by
  induction l with
  | nil => cases h
  | cons d r ih =>
    by_cases q : c = d
    · exact ⟨[], r, by simp [q], by simp⟩
    · obtain ⟨a, b, e, n⟩ := ih (by simpa [q] using h)
      exact ⟨d :: a, b, by simp [e], by simp [q, n]⟩

theorem u3_dms_contains_char (s : String) (c : Char) : Rs.contains s (Rs.pChar c) = true ↔ c ∈ s.toList := by
  unfold Rs.contains
  constructor
  · intro h; by_contra g; rw [u3_dms_locate_none c _ g] at h; cases h
  · intro h
    obtain ⟨a, b, e, n⟩ := u3_dms_first _ _ h
    rw [e, u3_dms_locate_some c _ _ n]; rfl

/-! ## Numbers in base ten -/

theorem u3_dms_nat_text (n : Nat) : toString (n : Int) = String.ofList (Nat.toDigits 10 n) := rfl

theorem u3_dms_digit (c : Char) : Rs.isDigit (Rs.cp c) = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Rs.isDigit Rs.cp
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem u3_dms_toDigits (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, Rs.isDigit (Rs.cp c) = true := by
  intro c hc
  have h := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
  unfold Char.isDigit at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact (u3_dms_digit c).2 ⟨UInt32.le_iff_toNat_le.mp h.1, UInt32.le_iff_toNat_le.mp h.2⟩

theorem u3_dms_digits (n : Nat) : Rs.digits (Nat.toDigits 10 n) = some n := by
  unfold Rs.digits
  have a : (Nat.toDigits 10 n).all (fun c => Rs.isDigit (Rs.cp c)) = true := List.all_eq_true.mpr (u3_dms_toDigits n)
  have e : (Nat.toDigits 10 n).isEmpty = false := by
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    cases h : Nat.toDigits 10 n with
    | nil => rw [h] at this; simp at this
    | cons a b => rfl
  rw [a, e, ite_eq_right (by decide)]
  have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by omega) (by omega)
  rw [Nat.ofDigitChars_eq_foldl] at this
  exact congrArg some this

theorem u3_dms_parse_nat (lo hi : Int) (n : Nat) (h1 : lo ≤ n) (h2 : (n : Int) ≤ hi) : Rs.parseInt lo hi (toString (n : Int)) = .ok (n : Int) := by
  rw [u3_dms_nat_text]
  unfold Rs.parseInt
  rw [String.toList_ofList]
  have d := u3_dms_digits n
  cases q : Nat.toDigits 10 n with
  | nil => rw [q] at d; cases d
  | cons c r =>
    have hc := (u3_dms_digit c).1 (u3_dms_toDigits n c (by rw [q]; simp))
    have n1 : c ≠ '+' := by rintro rfl; revert hc; decide
    have n2 : c ≠ '-' := by rintro rfl; revert hc; decide
    split
    · rename_i e; exact absurd (List.cons.inj e).1 n1
    · rename_i e; exact absurd (List.cons.inj e).1 n2
    · rw [← q, d]
      exact ite_eq_left ⟨h1, h2⟩

/-- The text of an integer is read back as it. -/
theorem u3_dms_parse_int (lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) : Rs.parseInt lo hi (toString x) = .ok x := by
  cases x with
  | ofNat n => exact u3_dms_parse_nat lo hi n h1 h2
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
    have d := u3_dms_digits (m + 1)
    have l0 : lo < 0 := by omega
    simp only [d, l0, ite_true]
    exact ite_eq_left ⟨h1, h2⟩

/-! ## The ends of a text -/

theorem u3_dms_strip_end (s : String) (c : Char) : Rs.stripSuffix s (Rs.pChar c) = if s.toList.getLast? = some c then some (String.ofList s.toList.dropLast) else none := by
  unfold Rs.stripSuffix
  have key : ∀ k, (Rs.pChar c (s.toList.drop k) == some (s.length - k)) = true ↔ k + 1 = s.toList.length ∧ s.toList.getLast? = some c := by
    intro k
    rw [u3_dms_pChar, ← String.length_toList]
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
theorem u3_dms_trim_end (s : String) (c : Char) : (Rs.trimEndMatches s (Rs.pChar c)).toList = (s.toList.reverse.dropWhile (· == c)).reverse := by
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
      rw [u3_dms_strip_end]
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

theorem u3_dms_none_or {β : Type} (x : Option β) : Option.or none x = x := by cases x <;> rfl

/-! ## Texts as bytes -/

theorem u3_dms_bytes (s : String) : (Rs.bytes s).toList = s.toList.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int) := by
  have e : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    exact String.toByteArray_ofList
  unfold Rs.bytes
  rw [e, Array.toList_map]
  simp [List.utf8Encode, List.map_flatMap]

theorem u3_dms_byte (c : Char) (h : c.toNat < 128) : (String.utf8EncodeChar c).map (fun b => (b.toNat : Int)) = [Rs.cp c] ∧ c.utf8Size = 1 := by
  have v : c.val.toNat = c.toNat := rfl
  constructor
  · unfold String.utf8EncodeChar
    simp only [v, show c.toNat ≤ 127 by omega, ite_true, List.map_cons, List.map_nil, Rs.cp]
    simp; omega
  · unfold Char.utf8Size
    rw [ite_eq_left]
    rw [UInt32.le_iff_toNat_le, v]; exact (by omega : c.toNat ≤ 127)

theorem u3_dms_byte_big (c : Char) (h : ¬ c.toNat < 128) : ∃ b r, (String.utf8EncodeChar c).map (fun b => (b.toNat : Int)) = b :: r ∧ 128 ≤ b := by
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

theorem u3_dms_ascii_flat (a : List Char) (h : ∀ c ∈ a, c.toNat < 128) : (a.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int)) = a.map Rs.cp := by
  induction a with
  | nil => rfl
  | cons c r ih => rw [List.flatMap_cons, (u3_dms_byte c (h c (by simp))).1, ih fun d hd => h d (by simp [hd])]; rfl

theorem u3_dms_ascii_size (a : List Char) (h : ∀ c ∈ a, c.toNat < 128) : Rs.bytesOf a = a.length := by
  induction a with
  | nil => rfl
  | cons c r ih =>
    have := ih fun d hd => h d (by simp [hd])
    unfold Rs.bytesOf at this ⊢
    rw [List.map_cons, List.sum_cons, this, (u3_dms_byte c (h c (by simp))).2, List.length_cons]; omega

/-- The byte after `a` characters of one byte each. -/
theorem u3_dms_at (s : String) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) (k : Int) (hk : k = a.length) :
    Rs.getO (Rs.bytes s) k = r.head?.bind fun c => ((String.utf8EncodeChar c).map fun b => (b.toNat : Int)).head? := by
  subst hk
  unfold Rs.getO
  rw [← Array.getElem?_toList, u3_dms_bytes, e, List.flatMap_append, u3_dms_ascii_flat a h, Int.toNat_natCast, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.sub_self]
  cases r with
  | nil => rfl
  | cons c t =>
    rw [List.flatMap_cons, List.head?_cons, Option.bind_some]
    by_cases q : c.toNat < 128
    · rw [(u3_dms_byte c q).1]; rfl
    · obtain ⟨b, l, hb, -⟩ := u3_dms_byte_big c q
      rw [hb]; rfl

theorem u3_dms_at_is (s : String) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) (k : Int) (hk : k = a.length) (d : Char) (hd : d.toNat < 128) :
    Rs.getO (Rs.bytes s) k = some (Rs.cp d) ↔ r.head? = some d := by
  rw [u3_dms_at s a r e h k hk]
  cases r with
  | nil => simp
  | cons c t =>
    rw [List.head?_cons, Option.bind_some]
    by_cases q : c.toNat < 128
    · rw [(u3_dms_byte c q).1]
      simp only [List.head?_cons, Option.some.injEq, Rs.cp]
      constructor
      · intro g; exact Char.toNat_inj.1 (by exact_mod_cast g)
      · rintro rfl; rfl
    · obtain ⟨b, l, hb, big⟩ := u3_dms_byte_big c q
      rw [hb]
      simp only [List.head?_cons, Option.some.injEq, Rs.cp]
      constructor
      · intro g; omega
      · rintro rfl; exact absurd hd q

theorem u3_dms_at_digit (s : String) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) (k : Int) (hk : k = a.length) :
    (Option.map (fun x => Rs.isDigit x) (Rs.getO (Rs.bytes s) k)).getD false = (Option.map (fun c => Rs.isDigit (Rs.cp c)) r.head?).getD false := by
  rw [u3_dms_at s a r e h k hk]
  cases r with
  | nil => rfl
  | cons c t =>
    rw [List.head?_cons, Option.bind_some]
    by_cases q : c.toNat < 128
    · rw [(u3_dms_byte c q).1]; rfl
    · obtain ⟨b, l, hb, big⟩ := u3_dms_byte_big c q
      rw [hb]
      have e1 : Rs.isDigit b = false := by rw [Bool.eq_false_iff]; intro g; unfold Rs.isDigit at g; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at g; omega
      have e2 : Rs.isDigit (Rs.cp c) = false := by rw [Bool.eq_false_iff]; intro g; have := (u3_dms_digit c).1 g; omega
      simp [e1, e2]

theorem u3_dms_size (s : String) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) :
    ((a.length : Int) + 1 = Int.ofNat (Rs.bytes s).size) ↔ ∃ c, r = [c] ∧ c.toNat < 128 := by
  have sz : (Rs.bytes s).size = a.length + (r.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int)).length := by
    rw [← Array.length_toList, u3_dms_bytes, e, List.flatMap_append, u3_dms_ascii_flat a h, List.length_append, List.length_map]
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
    rw [u3_dms_ascii_flat [c] (by simpa using hc)]
    simp

theorem u3_dms_takeBytes (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem u3_dms_slen (s : String) : Rs.slen s = Rs.bytesOf s.toList := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  generalize s.toList = l
  simp only [Rs.slen, Rs.bytesOf]
  congr 1
  induction l with
  | nil => rfl
  | cons c r ih => rw [List.map_cons, List.sum_cons, ← ih, String.ofList_cons]; simp

/-- The bytes from the end of `a` to the end of `b`. -/
theorem u3_dms_getStr (s : String) (a b r : List Char) (e : s.toList = a ++ b ++ r) (lo hi : Int) (h1 : lo = Rs.bytesOf a) (h2 : hi = Rs.bytesOf (a ++ b)) :
    Rs.getStr s lo hi = some (String.ofList b) := by
  have le : Rs.bytesOf a ≤ Rs.bytesOf (a ++ b) := by unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; omega
  subst h1 h2
  unfold Rs.getStr
  rw [ite_eq_right (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega), Int.toNat_natCast, Int.toNat_natCast, e, u3_dms_takeBytes]
  rw [List.append_assoc, u3_dms_takeBytes]
  simp

/-! ## The names and the angles -/

/-- A program runs the inverse exactly when its name starts with `inv`. -/
theorem u3_direction_of (program : String) :
    Gen.bin.dms.direction_of (α := α) program = .Inverse ↔ ∃ t, program = "inv" ++ t := by
  rw [← u3_dms_starts]
  unfold Gen.bin.dms.direction_of
  by_cases h : Rs.startsWith program (Rs.pStr "inv") = true
  · simp [h]
  · simp [h]

/-- By definition: the angle and the bytes read are those of the library. -/
theorem u3_dmstor (text : Array Int) : Gen.bin.dms.dmstor (α := α) text = Gen.dms.dmstor_with_end text := rfl

/-- By definition: the text of the library, with a minus sign when `pos` is zero, else with the two letters, and no limit of length. -/
theorem u3_rtodms (value : α) (format : Gen.dms.DmsFormat) (pos neg : Int) :
    Gen.bin.dms.rtodms value format pos neg =
      Gen.dms.rtodms value (if pos = 0 then .Minus else .Hemisphere (Char.ofNat pos.toNat) (Char.ofNat neg.toNat)) format (2 ^ 64 - 1) := rfl

theorem u3_dms_no_slash (name : String) (h : '/' ∉ name.toList) : Rs.rsplitOnce name (Rs.pChar '/') = none ∧ Rs.trimEndMatches name (Rs.pChar '/') = name := by
  constructor
  · unfold Rs.rsplitOnce Rs.locateLast
    have : (List.range (name.toList.length + 1)).reverse.findSome? (fun k => (Rs.pChar '/' (name.toList.drop k)).map fun n => (k, n)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro k _
      rw [u3_dms_pChar]
      cases q : name.toList.drop k with
      | nil => rfl
      | cons d r =>
        have : d ∈ name.toList := List.mem_of_mem_drop (by rw [q]; simp)
        have hd : d ≠ '/' := fun e => h (e ▸ this)
        simp [hd]
    rw [this]; rfl
  · apply String.toList_inj.mp
    rw [u3_dms_trim_end]
    cases q : name.toList.reverse with
    | nil => rw [← List.reverse_reverse (as := name.toList), q]; rfl
    | cons d r =>
      have : d ∈ name.toList := by rw [← List.mem_reverse, q]; simp
      have hd : d ≠ '/' := fun e => h (e ▸ this)
      rw [List.dropWhile_cons_of_neg (by simpa using hd), ← q, List.reverse_reverse]

/-- A path `dir/name` ends with `name`. -/
theorem u3_dms_last_part (dir name : String) (h : '/' ∉ name.toList) (h0 : name ≠ "") (h1 : name ≠ "..") :
    Rs.fileName (dir ++ "/" ++ name) = some name := by
  have hn : name.toList ≠ [] := fun e => h0 (String.toList_inj.mp e)
  have t : Rs.trimEndMatches (dir ++ "/" ++ name) (Rs.pChar '/') = dir ++ "/" ++ name := by
    apply String.toList_inj.mp
    rw [u3_dms_trim_end]
    have e : (dir ++ "/" ++ name).toList.reverse = name.toList.reverse ++ '/' :: dir.toList.reverse := by simp
    cases q : name.toList.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp q) hn
    | cons d r =>
      have : d ∈ name.toList := by rw [← List.mem_reverse, q]; simp
      have hd : d ≠ '/' := fun e => h (e ▸ this)
      rw [e, q, List.cons_append, List.dropWhile_cons_of_neg (by simpa using hd), ← List.cons_append, ← q, ← e, List.reverse_reverse]
  have l : (dir ++ "/" ++ name).toList = dir.toList ++ '/' :: name.toList := by simp
  have r : Rs.rsplitOnce (dir ++ "/" ++ name) (Rs.pChar '/') = some (dir, name) := by
    unfold Rs.rsplitOnce Rs.locateLast
    rw [l]
    have : (List.range ((dir.toList ++ '/' :: name.toList).length + 1)).reverse.findSome? (fun k => (Rs.pChar '/' ((dir.toList ++ '/' :: name.toList).drop k)).map fun n => (k, n)) = some (dir.toList.length, 1) := by
      have s1 : (dir.toList ++ '/' :: name.toList).length + 1 = dir.toList.length + 1 + (name.toList.length + 1) := by simp; omega
      rw [s1, List.range_add, List.reverse_append, List.findSome?_append]
      have a : (List.map (fun x => dir.toList.length + 1 + x) (List.range (name.toList.length + 1))).reverse.findSome? (fun k => (Rs.pChar '/' ((dir.toList ++ '/' :: name.toList).drop k)).map fun n => (k, n)) = none := by
        rw [List.findSome?_eq_none_iff]
        intro k hk
        rw [List.mem_reverse, List.mem_map] at hk
        obtain ⟨j, -, rfl⟩ := hk
        have : (dir.toList ++ '/' :: name.toList).drop (dir.toList.length + 1 + j) = name.toList.drop j := by
          rw [show dir.toList ++ '/' :: name.toList = (dir.toList ++ ['/']) ++ name.toList by simp, ← List.drop_drop, List.drop_left' (by simp)]
        rw [this, u3_dms_pChar]
        cases q : name.toList.drop j with
        | nil => rfl
        | cons d r =>
          have : d ∈ name.toList := List.mem_of_mem_drop (by rw [q]; simp)
          have hd : d ≠ '/' := fun e => h (e ▸ this)
          simp [hd]
      rw [a, List.range_succ, List.reverse_append, List.findSome?_append, u3_dms_none_or]
      simp [u3_dms_pChar]
    rw [this]
    have d : List.drop (dir.toList.length + 1) (dir.toList ++ '/' :: name.toList) = name.toList := by
      rw [show dir.toList ++ '/' :: name.toList = (dir.toList ++ ['/']) ++ name.toList by simp]
      exact List.drop_left' (by simp)
    simp only [Option.map_some]
    rw [d, List.take_left, String.ofList_toList, String.ofList_toList]
  unfold Rs.fileName
  dsimp only
  rw [t, r]
  dsimp only
  rw [ite_eq_right (by rintro (e | e); exacts [h0 e, h1 e])]

/-- The name of the program: the last part of a path, a first word without `/` as it is, nothing when there is no word. -/
theorem u3_program_name (dir name : String) (rest : List String) (h : '/' ∉ name.toList) :
    Gen.bin.dms.program_name (α := α) #[] = "" ∧ Gen.bin.dms.program_name (α := α) (name :: rest).toArray = name ∧
    (name ≠ "" → name ≠ ".." → Gen.bin.dms.program_name (α := α) ((dir ++ "/" ++ name) :: rest).toArray = name) := by
  have e : ∀ a : String, Gen.bin.dms.program_name (α := α) (a :: rest).toArray = (Rs.fileName a).getD a := by
    intro a
    have : Gen.bin.dms.program_name (α := α) (a :: rest).toArray = (Option.map (fun name => name) (Rs.fileName a)).getD a := by
      unfold Gen.bin.dms.program_name Rs.getO; simp
    rw [this]
    cases Rs.fileName a <;> rfl
  have g : ∀ name : String, '/' ∉ name.toList → (Rs.fileName name).getD name = name := by
    intro name h
    unfold Rs.fileName
    dsimp only
    rw [(u3_dms_no_slash name h).2, (u3_dms_no_slash name h).1]
    dsimp only
    split_ifs <;> rfl
  refine ⟨?_, by rw [e, g _ h], fun h0 h1 => by rw [e, u3_dms_last_part dir name h h0 h1]; rfl⟩
  have : Gen.bin.dms.program_name (α := α) #[] = (Option.map (fun name => name) (Rs.fileName "")).getD "" := by
    unfold Gen.bin.dms.program_name Rs.getO; rfl
  have q := g "" (by simp)
  rw [this]
  revert q
  cases Rs.fileName "" <;> exact id

/-! ## Numbers as C writes them -/

/-- A number has a text of its own exactly when it is no finite number: `nan` or `-nan` by its sign, `inf` or `-inf`. -/
theorem u3_non_finite (value : α) :
    (Gen.bin.dms.non_finite value = none ↔ Num.isNan value = false ∧ Num.isInfinite value = false) ∧
    (Num.isNan value = true → Gen.bin.dms.non_finite value = some (if Num.isSignNegative value = true then "-nan" else "nan")) ∧
    (Num.isNan value = false → Num.isInfinite value = true → Gen.bin.dms.non_finite value = some (if value > 0.0 then "inf" else "-inf")) := by
  unfold Gen.bin.dms.non_finite
  cases h : Num.isNan value <;> cases g : Num.isInfinite value <;> simp

/-- By definition: the text of a number that is not finite, else its decimals. -/
theorem u3_c_fixed (value : α) (precision : Int) :
    Gen.bin.dms.c_fixed value precision = (Gen.bin.dms.non_finite value).getD (Num.fixed precision.toNat value) := by
  unfold Gen.bin.dms.c_fixed
  cases Gen.bin.dms.non_finite value <;> rfl

/-- How C writes the exponent `x`: `e`, its sign always, two digits at least. -/
def u3_exponent (x : Int) : String := "e" ++ String.singleton (if x < 0 then '-' else '+') ++ Rs.padLeft 2 '0' (toString (Int.ofNat x.natAbs))

/-- A finite number that Rust writes `m`, `e` and the exponent `x` keeps the mantissa `m` and the exponent `x`, written as C does. -/
theorem u3_c_exponent (value : α) (precision : Int) :
    (∀ t, Gen.bin.dms.non_finite value = some t → Gen.bin.dms.c_exponent value precision = t) ∧
    ∀ (m : String) (x : Int), Gen.bin.dms.non_finite value = none → Num.expo precision.toNat value = m ++ "e" ++ toString x → 'e' ∉ m.toList →
      -2 ^ 31 ≤ x → x < 2 ^ 31 → Gen.bin.dms.c_exponent value precision = m ++ u3_exponent x := by
  unfold Gen.bin.dms.c_exponent
  dsimp only [id_pure, id_run]
  constructor
  · intro t h; rw [h]
  · intro m x h e hm h1 h2
    rw [h, e]
    dsimp only
    have := u3_dms_split_once m (toString x) 'e' hm
    rw [show m ++ "e" ++ toString x = m ++ String.singleton 'e' ++ toString x from rfl, this, Option.getD_some]
    dsimp only
    rw [u3_dms_parse_int _ _ x (by omega) (by omega)]
    unfold u3_exponent
    simp only [Except.toOption, Option.getD_some, ← String.append_assoc]
    rfl

/-- A text without a point is kept. In a text with one, the zeros at the end of the decimals go, and the point too when no decimal is left. -/
theorem u3_trim_fraction (w f : String) (zeros : Nat) (hw : '.' ∉ w.toList) (hf : '.' ∉ f.toList) (last : f.toList.getLast? ≠ some '0') :
    Gen.bin.dms.trim_fraction (α := α) w = w ∧
    Gen.bin.dms.trim_fraction (α := α) (w ++ "." ++ f ++ String.ofList (List.replicate zeros '0')) = if f = "" then w else w ++ "." ++ f := by
  have np : ∀ l : List Char, '.' ∉ l → (l.reverse.dropWhile (· == '.')).reverse = l := by
    intro l h
    cases q : l.reverse with
    | nil => rw [List.reverse_eq_nil_iff.mp q]; rfl
    | cons d r =>
      have : d ∈ l := by rw [← List.mem_reverse, q]; simp
      have hd : d ≠ '.' := fun e => h (e ▸ this)
      rw [List.dropWhile_cons_of_neg (by simpa using hd), ← q, List.reverse_reverse]
  have z : ∀ n (l : List Char), (List.replicate n '0' ++ l).dropWhile (· == '0') = l.dropWhile (· == '0') := by
    intro n l; induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by simp), ih]
  unfold Gen.bin.dms.trim_fraction
  dsimp only [id_pure, id_run]
  constructor
  · rw [ite_eq_left (by rw [u3_dms_contains_char]; exact hw)]
  · rw [ite_eq_right (by rw [u3_dms_contains_char, not_not]; simp)]
    apply String.toList_inj.mp
    rw [u3_dms_trim_end, u3_dms_trim_end]
    have e : (w ++ "." ++ f ++ String.ofList (List.replicate zeros '0')).toList.reverse = List.replicate zeros '0' ++ (f.toList.reverse ++ '.' :: w.toList.reverse) := by simp
    rw [e, z]
    by_cases q : f = ""
    · subst q
      simp only [String.toList_empty, List.reverse_nil, List.nil_append]
      rw [List.dropWhile_cons_of_neg (by decide), List.reverse_reverse, List.dropWhile_cons_of_pos (by decide), np _ hw]; rfl
    · rw [ite_eq_right q]
      cases p : f.toList.reverse with
      | nil => exact absurd (String.toList_inj.mp (by simpa using p)) q
      | cons d r =>
        have m : d ∈ f.toList := by rw [← List.mem_reverse, p]; simp
        have h1 : d ≠ '.' := fun e => hf (e ▸ m)
        have h0 : d ≠ '0' := by
          rintro rfl
          apply last
          rw [← List.head?_reverse, p]; rfl
        rw [List.cons_append, List.dropWhile_cons_of_neg (by simpa using h0), List.reverse_reverse, List.dropWhile_cons_of_neg (by simpa using h1),
          ← List.cons_append, ← p]
        simp

/-- `%g`: a finite number whose exponent `x`, at one digit less than the precision (one at least), is under -4 or not under the precision keeps the short form with its exponent; any other is written with its decimals. The zeros at the end go in both. -/
theorem u3_c_general (value : α) (precision : Int) (hp : precision < 2 ^ 63) :
    (∀ t, Gen.bin.dms.non_finite value = some t → Gen.bin.dms.c_general value precision = t) ∧
    ∀ (m : String) (x : Int), Gen.bin.dms.non_finite value = none → Num.expo (max precision 1 - 1).toNat value = m ++ "e" ++ toString x → 'e' ∉ m.toList →
      -2 ^ 31 ≤ x → x < 2 ^ 31 → Gen.bin.dms.c_general value precision =
        if x < -4 ∨ max precision 1 ≤ x then Gen.bin.dms.trim_fraction (α := α) m ++ u3_exponent x
        else Gen.bin.dms.trim_fraction (α := α) (Num.fixed (max precision 1 - 1 - x).toNat value) := by
  unfold Gen.bin.dms.c_general Rs.imax
  dsimp only [id_pure, id_run]
  constructor
  · intro t h; rw [h]
  · intro m x h e hm h1 h2
    have s := u3_dms_split_once m (toString x) 'e' hm
    have s : Rs.splitOnce (Num.expo (max precision 1 - 1).toNat value) (Rs.pChar 'e') = some (m, toString x) := by
      rw [e]; exact s
    rw [h]
    dsimp only
    rw [s]
    have n1 := u3_dms_parse_int (-(2 ^ 63)) (2 ^ 63 - 1) x (by omega) (by omega)
    have n2 := u3_dms_parse_int (-(2 ^ 31)) (2 ^ 31 - 1) x (by omega) (by omega)
    have p1 : 1 ≤ max precision 1 := le_max_right _ _
    have p2 : max precision 1 < 2 ^ 63 := max_lt hp (by norm_num)
    have n3 : (if -(2 ^ 63) ≤ max precision 1 ∧ max precision 1 ≤ 2 ^ 63 - 1 then Except.ok (max precision 1) else Except.error () : Except Unit Int) = .ok (max precision 1) := ite_eq_left (by omega)
    simp only [Option.bind_some, Option.getD_some, n1, n2, n3, Except.toOption, ge_iff_le]
    by_cases c : x < -4 ∨ max precision 1 ≤ x
    · rw [ite_eq_left c, ite_eq_left c]
      unfold u3_exponent
      simp only [← String.append_assoc]
    · rw [ite_eq_right c, ite_eq_right c, ite_eq_left (by omega)]
      rfl

/-! ## The format of one number -/

/-- The digits at the front. -/
def u3_digits (l : List Char) : List Char := l.takeWhile fun c => Rs.isDigit (Rs.cp c)

/-- What follows the digits at the front. -/
def u3_after (l : List Char) : List Char := l.dropWhile fun c => Rs.isDigit (Rs.cp c)

/-- The number a run of digits writes, 0 for no digit; nothing over 1000. -/
def u3_count (w : List Char) : Option Int :=
  let n : Nat := w.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
  if n ≤ 1000 then some (n : Int) else none

/-- The number for a letter, in either case; nothing for any other letter. -/
def u3_converted (value : α) (letter : Char) (precision : Int) : Option String :=
  if letter = 'f' ∨ letter = 'F' then some (Gen.bin.dms.c_fixed value precision)
  else if letter = 'e' ∨ letter = 'E' then some (Gen.bin.dms.c_exponent value precision)
  else if letter = 'g' ∨ letter = 'G' then some (Gen.bin.dms.c_general value precision)
  else none

/-- `body` brought to `width`: zeros between the sign and the digits, or blanks before. -/
def u3_filled (zeros : Bool) (width : Int) (body : String) : String :=
  if Rs.slen body ≥ width then body
  else if zeros = true then
    match body.toList with
    | c :: r => if c = '-' ∨ c = '+' then String.singleton c ++ Rs.repeatS "0" (width - Rs.slen body) ++ String.ofList r else Rs.repeatS "0" (width - Rs.slen body) ++ body
    | [] => Rs.repeatS "0" (width - Rs.slen body)
  else Rs.repeatS " " (width - Rs.slen body) ++ body

/-- The end of a format: one letter, and nothing after it. -/
def u3_letter (value : α) (plus zeros : Bool) (width precision : Int) : List Char → Option String
  | [letter] => (u3_converted value letter precision).map fun body =>
      let body := if 'A' ≤ letter ∧ letter ≤ 'Z' then Rs.upper body else body
      u3_filled (zeros && Num.isFinite value) width (if plus = true ∧ body.toList.head? ≠ some '-' then "+" ++ body else body)
  | _ => none

/-- After the width: `.` and the digits of the precision, 6 without a point, 0 with a point alone. -/
def u3_precision (value : α) (plus zeros : Bool) (width : Int) : List Char → Option String
  | '.' :: r => (u3_count (u3_digits r)).bind fun precision => u3_letter value plus zeros width precision (u3_after r)
  | r => u3_letter value plus zeros width 6 r

/-- After `%` and `+`: the digits of the width; a zero at the front asks for zeros. -/
def u3_width (value : α) (plus : Bool) (r : List Char) : Option String :=
  (u3_count (u3_digits r)).bind fun width => u3_precision value plus (decide (r.head? = some '0')) width (u3_after r)

/-- The format of C: `%`, `+` or nothing, the width, the precision, the letter. -/
def u3_printf (value : α) : List Char → Option String
  | '%' :: '+' :: r => u3_width value true r
  | '%' :: r => u3_width value false r
  | _ => none

theorem u3_dms_digit_loop (s : String) (l : List ℕ) (a r : List Char) (e : s.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) (hl : (u3_digits r).length < l.length) :
    (forIn l (a.length : Int) fun (x : ℕ) (__s : Int) =>
      if ¬(Option.map (fun x__ => Rs.isDigit x__) (Rs.getO (Rs.bytes s) __s)).getD false = true then some (ForInStep.done __s)
      else some (ForInStep.yield (__s + 1))) = some ((a ++ u3_digits r).length : Int) := by
  induction l generalizing a r with
  | nil => simp at hl
  | cons n l ih =>
    rw [List.forIn_cons]
    rw [u3_dms_at_digit s a r e h _ rfl]
    cases r with
    | nil => simp [u3_digits]
    | cons c t =>
      cases q : Rs.isDigit (Rs.cp c) with
      | false => simp [u3_digits, q]
      | true =>
        have w : u3_digits (c :: t) = c :: u3_digits t := by unfold u3_digits; rw [List.takeWhile_cons, q]; rfl
        rw [w] at hl ⊢
        have := ih (a ++ [c]) t (by simp [e]) (by
          intro d hd
          rcases List.mem_append.mp hd with g | g
          · exact h d g
          · rw [List.mem_singleton.mp g]; have := (u3_dms_digit c).1 q; omega) (by simp at hl; omega)
        have e2 : ((a ++ [c]).length : Int) = a.length + 1 := by simp
        rw [e2] at this
        simp only [List.head?_cons, Option.map_some, Option.getD_some, q, not_true_eq_false, ite_false]
        rw [show a ++ c :: u3_digits t = a ++ [c] ++ u3_digits t by simp]
        exact this

theorem u3_dms_count (w : List Char) (h : ∀ c ∈ w, Rs.isDigit (Rs.cp c) = true) (h0 : w ≠ []) :
    Gen.bin.dms.field_size (α := α) (String.ofList w) = u3_count w := by
  have d : Rs.digits w = some (w.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) := by
    unfold Rs.digits
    rw [List.all_eq_true.mpr h, ite_eq_right]
    cases w with
    | nil => exact absurd rfl h0
    | cons a b => simp
  unfold Gen.bin.dms.field_size Rs.parseInt u3_count
  rw [String.toList_ofList]
  cases w with
  | nil => exact absurd rfl h0
  | cons c r =>
    have hc := (u3_dms_digit c).1 (h c (by simp))
    have n1 : c ≠ '+' := by rintro rfl; revert hc; decide
    have n2 : c ≠ '-' := by rintro rfl; revert hc; decide
    split
    · rename_i e; exact absurd (List.cons.inj e).1 n1
    · rename_i e; exact absurd (List.cons.inj e).1 n2
    · rw [d]
      generalize (c :: r).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 = n
      dsimp only [Option.map_some]
      simp only [Int.ofNat_eq_natCast]
      by_cases q : n ≤ 1000
      · rw [ite_eq_left q, ite_eq_left ⟨Int.natCast_nonneg n, by show (n : Int) ≤ _; omega⟩]
        show Option.filter _ (some (n : Int)) = _
        rw [Option.filter_some, ite_eq_left (by simpa using q)]
      · rw [ite_eq_right q]
        by_cases g : 0 ≤ (n : Int) ∧ (n : Int) ≤ 2 ^ 64 - 1
        · rw [ite_eq_left g]
          show Option.filter _ (some (n : Int)) = _
          rw [Option.filter_some, ite_eq_right (by simpa using q)]
        · rw [ite_eq_right g]; rfl

/-- The end of `format_number`, from the letter on. -/
def u3_model_end (spec : String) (value : α) (plus zero_pad : Bool) (width precision i : Int) : Option String :=
  if (i + (1 : Int)) ≠ (Int.ofNat (Rs.bytes spec).size) then none
  else
    have conversion := Rs.idx (Rs.bytes spec) i
    have upper := Rs.isUpper conversion
    have t'7 : String := default
    have finish := fun (_ : Unit) (t'7 : String) =>
      have body := t'7
      have body'12 := if upper = true then Rs.upper body else body
      have body'13 := if plus = true ∧ ¬Rs.startsWith body'12 (Rs.pChar '-') = true then "+" ++ body'12 else body'12
      have length := Rs.slen body'13
      if length ≥ width then some body'13
      else
        have fill := width - length
        if zero_pad = true ∧ Num.isFinite value = true then
          match (match Rs.stripPrefix body'13 (Rs.pAny #['-', '+']) with
            | some rest => (Rs.sliceStr body'13 0 1, rest)
            | none => ("", body'13)) with
          | (sign, digits) => some (sign ++ Rs.repeatS "0" fill ++ digits)
        else some (Rs.repeatS " " fill ++ body'13)
    match Rs.lowerI conversion with
    | 102 =>
      have t'7 := Gen.bin.dms.c_fixed value precision
      finish () t'7
    | 101 =>
      have t'7 := Gen.bin.dms.c_exponent value precision
      finish () t'7
    | 103 =>
      have t'7 := Gen.bin.dms.c_general value precision
      finish () t'7
    | _ => none

/-- `format_number` from the precision on. -/
def u3_model_precision (spec : String) (value : α) (plus zero_pad : Bool) (i width : Int) : Option String :=
  if (Rs.getO (Rs.bytes spec) i) = (some (46 : Int)) then
    (forIn [0:Rs.loopFuel] (i + 1) fun (_ : ℕ) (s : Int) =>
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO (Rs.bytes spec) s)).getD false) = true) then some (ForInStep.done s) else some (ForInStep.yield (s + 1))).bind fun j =>
    if j > i + 1 then (Rs.getStr spec (i + 1) j).bind fun t => (Gen.bin.dms.field_size (α := α) t).bind fun p => u3_model_end spec value plus zero_pad width p j
    else u3_model_end spec value plus zero_pad width 0 j
  else u3_model_end spec value plus zero_pad width 6 i

/-- `format_number` from the width on. -/
def u3_model_width (spec : String) (value : α) (plus : Bool) (i : Int) : Option String :=
  (forIn [0:Rs.loopFuel] i fun (_ : ℕ) (s : Int) =>
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO (Rs.bytes spec) s)).getD false) = true) then some (ForInStep.done s) else some (ForInStep.yield (s + 1))).bind fun j =>
    if j > i then (Rs.getStr spec i j).bind fun t => (Gen.bin.dms.field_size (α := α) t).bind fun w => u3_model_precision spec value plus (decide (Rs.getO (Rs.bytes spec) i = some 48)) j w
    else u3_model_precision spec value plus (decide (Rs.getO (Rs.bytes spec) i = some 48)) j 0

theorem u3_dms_shape (spec : String) (value : α) :
    Gen.bin.dms.format_number spec value = if Rs.getO (Rs.bytes spec) 0 ≠ some 37 then none
      else if Rs.getO (Rs.bytes spec) 1 = some 43 then u3_model_width spec value true (1 + 1) else u3_model_width spec value false 1 := by
  unfold Gen.bin.dms.format_number
  by_cases h : Rs.getO (Rs.bytes spec) 0 ≠ some 37
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    extract_lets i plus t1 p6 t7 z0 jp i'
    have key : ∀ i0, jp () i0 = u3_model_width spec value plus i0 := by
      intro i0
      refine congrArg (Option.bind _) (funext fun j => ?_)
      extract_lets i zero_pad i4 start jp2
      have key2 : ∀ w, jp2 () w = u3_model_precision spec value plus zero_pad j w := by
        intro w
        dsimp -zeta only [jp2]
        extract_lets width jp3
        have key3 : ∀ i p, jp3 () i p = u3_model_end spec value plus zero_pad w p i := by
          intro i p
          exact rfl
        clear_value jp3
        unfold u3_model_precision
        refine ite_congr rfl (fun _ => ?_) (fun _ => key3 _ _)
        refine congrArg (Option.bind _) (funext fun j => ?_)
        extract_lets i5 jp4
        have key4 : ∀ p, jp4 () p = u3_model_end spec value plus zero_pad w p j := fun p => key3 _ _
        clear_value jp4
        refine ite_congr rfl (fun _ => ?_) (fun _ => key4 _)
        refine congrArg (Option.bind _) (funext fun t => ?_)
        exact congrArg (Option.bind _) (funext fun w => key4 _)
      clear_value jp2
      refine ite_congr rfl (fun _ => ?_) (fun _ => key2 _)
      refine congrArg (Option.bind _) (funext fun t => ?_)
      exact congrArg (Option.bind _) (funext fun w => key2 _)
    clear_value jp
    rw [key, key]
    by_cases g : Rs.getO (Rs.bytes spec) 1 = some 43
    · have g' : plus = true := decide_eq_true g
      rw [ite_eq_left g, ite_eq_left g', g']
    · have g' : plus = false := decide_eq_false g
      rw [ite_eq_right g, ite_eq_right (by rw [g']; decide), g']

theorem u3_dms_sign (body : String) (fill : String) :
    (match (match Rs.stripPrefix body (Rs.pAny #['-', '+']) with
            | some rest => (Rs.sliceStr body 0 1, rest)
            | none => ("", body)) with
          | (sign, digits) => some (sign ++ fill ++ digits)) =
      some (match body.toList with
        | c :: r => if c = '-' ∨ c = '+' then String.singleton c ++ fill ++ String.ofList r else fill ++ body
        | [] => fill) := by
  have e : Rs.stripPrefix body (Rs.pAny #['-', '+']) = match body.toList with
      | c :: r => if c = '-' ∨ c = '+' then some (String.ofList r) else none
      | [] => none := by
    unfold Rs.stripPrefix Rs.pAny
    cases body.toList with
    | nil => rfl
    | cons c r =>
      unfold Rs.pFn
      dsimp only
      by_cases h : c = '-' ∨ c = '+'
      · rw [ite_eq_left h, ite_eq_left (by simpa using h)]; rfl
      · rw [ite_eq_right h, ite_eq_right (by simpa using h)]; rfl
  rw [e]
  cases q : body.toList with
  | nil =>
    dsimp only
    have : body = "" := String.toList_inj.mp q
    subst this
    simp
  | cons c r =>
    dsimp only
    by_cases h : c = '-' ∨ c = '+'
    · rw [ite_eq_left h, ite_eq_left h]
      dsimp only
      have a : c.toNat < 128 := by rcases h with rfl | rfl <;> decide
      have g : Rs.sliceStr body 0 1 = String.singleton c := by
        unfold Rs.sliceStr
        rw [u3_dms_getStr body [] [c] r (by simpa using q) 0 1 rfl (by simp [Rs.bytesOf, (u3_dms_byte c a).2]), Option.getD_some]
        rfl
      rw [g]
    · rw [ite_eq_right h, ite_eq_right h]
      simp

theorem u3_dms_end (spec : String) (value : α) (plus zeros : Bool) (width precision : Int) (a r : List Char) (e : spec.toList = a ++ r)
    (h : ∀ c ∈ a, c.toNat < 128) (i : Int) (hi : i = a.length) :
    u3_model_end spec value plus zeros width precision i = u3_letter value plus zeros width precision r := by
  unfold u3_model_end
  have sz := u3_dms_size spec a r e h
  subst hi
  by_cases q : ∃ c, r = [c] ∧ c.toNat < 128
  · rw [ite_eq_right (not_not.mpr (sz.2 q))]
    obtain ⟨c, rfl, hc⟩ := q
    have hb : Rs.idx (Rs.bytes spec) (a.length : Int) = Rs.cp c := by
      have := (u3_dms_at_is spec a [c] e h a.length rfl c hc).2 rfl
      unfold Rs.getO at this
      unfold Rs.idx
      rw [Array.getD_eq_getD_getElem?, this]; rfl
    have up : Rs.isUpper (Rs.cp c) = true ↔ 'A' ≤ c ∧ c ≤ 'Z' := by
      unfold Rs.isUpper Rs.cp
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      have h1 : 'A' ≤ c ↔ 65 ≤ c.toNat := Iff.trans Char.le_def UInt32.le_iff_toNat_le
      have h2 : c ≤ 'Z' ↔ c.toNat ≤ 90 := Iff.trans Char.le_def UInt32.le_iff_toNat_le
      rw [h1, h2]; omega
    rw [hb]
    have fin : ∀ body : String, (have body := body
      have body'12 := if Rs.isUpper (Rs.cp c) = true then Rs.upper body else body
      have body'13 := if plus = true ∧ ¬Rs.startsWith body'12 (Rs.pChar '-') = true then "+" ++ body'12 else body'12
      have length := Rs.slen body'13
      if length ≥ width then some body'13
      else
        have fill := width - length
        if zeros = true ∧ Num.isFinite value = true then
          match (match Rs.stripPrefix body'13 (Rs.pAny #['-', '+']) with
            | some rest => (Rs.sliceStr body'13 0 1, rest)
            | none => ("", body'13)) with
          | (sign, digits) => some (sign ++ Rs.repeatS "0" fill ++ digits)
        else some (Rs.repeatS " " fill ++ body'13)) = some (
      let body := if 'A' ≤ c ∧ c ≤ 'Z' then Rs.upper body else body
      u3_filled (zeros && Num.isFinite value) width (if plus = true ∧ body.toList.head? ≠ some '-' then "+" ++ body else body)) := by
      intro body
      have e1 : (if Rs.isUpper (Rs.cp c) = true then Rs.upper body else body) = (if 'A' ≤ c ∧ c ≤ 'Z' then Rs.upper body else body) := by
        by_cases g : Rs.isUpper (Rs.cp c) = true
        · rw [ite_eq_left g, ite_eq_left (up.1 g)]
        · rw [ite_eq_right g, ite_eq_right (fun k => g (up.2 k))]
      dsimp only
      rw [e1]
      generalize (if 'A' ≤ c ∧ c ≤ 'Z' then Rs.upper body else body) = body
      have e2 : (if plus = true ∧ ¬Rs.startsWith body (Rs.pChar '-') = true then "+" ++ body else body) = (if plus = true ∧ body.toList.head? ≠ some '-' then "+" ++ body else body) := by
        by_cases g : plus = true ∧ ¬Rs.startsWith body (Rs.pChar '-') = true
        · rw [ite_eq_left g, ite_eq_left ⟨g.1, fun k => g.2 ((u3_dms_starts_char _ _).2 k)⟩]
        · rw [ite_eq_right g, ite_eq_right (fun k => g ⟨k.1, fun m => k.2 ((u3_dms_starts_char _ _).1 m)⟩)]
      rw [e2]
      generalize (if plus = true ∧ body.toList.head? ≠ some '-' then "+" ++ body else body) = body
      unfold u3_filled
      by_cases w : Rs.slen body ≥ width
      · rw [ite_eq_left w, ite_eq_left w]
      · rw [ite_eq_right w, ite_eq_right w]
        by_cases z : zeros = true ∧ Num.isFinite value = true
        · rw [ite_eq_left z, ite_eq_left (by rw [z.1, z.2]; rfl)]; exact u3_dms_sign _ _
        · rw [ite_eq_right z, ite_eq_right (by rwa [Bool.and_eq_true])]
    unfold u3_letter u3_converted
    dsimp only
    by_cases c1 : c = 'f' ∨ c = 'F'
    · rw [ite_eq_left c1]
      have : Rs.lowerI (Rs.cp c) = 102 := by rcases c1 with rfl | rfl <;> decide
      rw [this]
      exact fin _
    by_cases c2 : c = 'e' ∨ c = 'E'
    · rw [ite_eq_right c1, ite_eq_left c2]
      have : Rs.lowerI (Rs.cp c) = 101 := by rcases c2 with rfl | rfl <;> decide
      rw [this]
      exact fin _
    by_cases c3 : c = 'g' ∨ c = 'G'
    · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
      have : Rs.lowerI (Rs.cp c) = 103 := by rcases c3 with rfl | rfl <;> decide
      rw [this]
      exact fin _
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
    have no : ∀ n : ℕ, 97 ≤ n → n ≤ 122 → Rs.lowerI (Rs.cp c) = n → c.toNat = n ∨ c.toNat = n - 32 := by
      intro n n1 n2 g
      unfold Rs.lowerI Rs.isUpper Rs.cp at g
      by_cases k : (decide (65 ≤ (c.toNat : Int)) && decide ((c.toNat : Int) ≤ 90)) = true
      · rw [ite_eq_left k] at g; omega
      · rw [ite_eq_right k] at g; omega
    split
    · next g => exact absurd ((no 102 (by omega) (by omega) g).imp (fun k => Char.toNat_inj.1 k) (fun k => Char.toNat_inj.1 k)) c1
    · next g => exact absurd ((no 101 (by omega) (by omega) g).imp (fun k => Char.toNat_inj.1 k) (fun k => Char.toNat_inj.1 k)) c2
    · next g => exact absurd ((no 103 (by omega) (by omega) g).imp (fun k => Char.toNat_inj.1 k) (fun k => Char.toNat_inj.1 k)) c3
    · rfl
  · rw [ite_eq_left (fun g => q (sz.1 g))]
    unfold u3_letter
    split
    · next c =>
      have hc : ¬ c.toNat < 128 := fun g => q ⟨c, rfl, g⟩
      unfold u3_converted
      rw [ite_eq_right, ite_eq_right, ite_eq_right]
      · rfl
      all_goals rintro (rfl | rfl) <;> exact hc (by decide)
    · rfl

theorem u3_dms_parts (r : List Char) : u3_digits r ++ u3_after r = r := List.takeWhile_append_dropWhile
theorem u3_dms_run (r : List Char) : ∀ c ∈ u3_digits r, Rs.isDigit (Rs.cp c) = true := fun c h => List.mem_takeWhile_imp (p := fun c => Rs.isDigit (Rs.cp c)) h

/-- A loop on the digits, then the number they write. -/
theorem u3_dms_number {β : Type} (spec : String) (a r : List Char) (e : spec.toList = a ++ r) (h : ∀ c ∈ a, c.toNat < 128) (few : r.length < Rs.loopFuel) (i : Int) (hi : i = a.length)
    (K : Int → Int → Option β) :
    ((forIn [0:Rs.loopFuel] i fun (_ : ℕ) (s : Int) =>
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO (Rs.bytes spec) s)).getD false) = true) then some (ForInStep.done s) else some (ForInStep.yield (s + 1))).bind fun j =>
      if j > i then (Rs.getStr spec i j).bind fun t => (Gen.bin.dms.field_size (α := α) t).bind fun w => K j w else K j 0) =
    (u3_count (u3_digits r)).bind fun w => K ((a ++ u3_digits r).length : Int) w := by
  subst hi
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have len : (u3_digits r).length ≤ r.length := by
    have := congrArg List.length (u3_dms_parts r); rw [List.length_append] at this; omega
  rw [u3_dms_digit_loop spec _ a r e h (by simp [Std.Legacy.Range.size]; omega), Option.bind_some]
  by_cases g : u3_digits r = []
  · rw [g, ite_eq_right (by simp)]
    rfl
  · have : (u3_digits r).length ≠ 0 := fun k => g (List.eq_nil_of_length_eq_zero k)
    rw [ite_eq_left (by rw [List.length_append]; push_cast; omega)]
    have hd : ∀ c ∈ a ++ u3_digits r, c.toNat < 128 := by
      intro c hc
      rcases List.mem_append.mp hc with k | k
      · exact h c k
      · have := (u3_dms_digit c).1 (u3_dms_run r c k); omega
    rw [u3_dms_getStr spec a (u3_digits r) (u3_after r) (by rw [e, List.append_assoc, u3_dms_parts]) _ _ (by rw [u3_dms_ascii_size a h]) (by rw [u3_dms_ascii_size _ hd]),
      Option.bind_some, u3_dms_count _ (u3_dms_run r) g]

theorem u3_dms_precision_eq (spec : String) (value : α) (plus zeros : Bool) (width : Int) (a r : List Char) (e : spec.toList = a ++ r)
    (h : ∀ c ∈ a, c.toNat < 128) (few : r.length < Rs.loopFuel) (i : Int) (hi : i = a.length) :
    u3_model_precision spec value plus zeros i width = u3_precision value plus zeros width r := by
  unfold u3_model_precision
  have dot : Rs.getO (Rs.bytes spec) i = some 46 ↔ r.head? = some '.' := u3_dms_at_is spec a r e h i hi '.' (by decide)
  by_cases q : r.head? = some '.'
  · rw [ite_eq_left (dot.2 q)]
    obtain ⟨t, rfl⟩ : ∃ t, r = '.' :: t := by
      cases r with
      | nil => cases q
      | cons c t => exact ⟨t, by rw [Option.some.inj q]⟩
    have h' : ∀ c ∈ a ++ ['.'], c.toNat < 128 := by
      intro c hc
      rcases List.mem_append.mp hc with k | k
      · exact h c k
      · rw [List.mem_singleton.mp k]; decide
    rw [u3_dms_number spec (a ++ ['.']) t (by simp [e]) h' (by simp at few; omega) (i + 1) (by simp [hi]) (fun j w => u3_model_end spec value plus zeros width w j)]
    unfold u3_precision
    refine congrArg _ (funext fun w => ?_)
    refine u3_dms_end spec value plus zeros width w (a ++ ['.'] ++ u3_digits t) (u3_after t) ?_ ?_ _ rfl
    · rw [List.append_assoc, u3_dms_parts, e]; simp
    · intro c hc
      rcases List.mem_append.mp hc with k | k
      · exact h' c k
      · have := (u3_dms_digit c).1 (u3_dms_run t c k); omega
  · rw [ite_eq_right (fun g => q (dot.1 g)), u3_dms_end spec value plus zeros width 6 a r e h i hi]
    unfold u3_precision
    split
    · exact absurd rfl q
    · rfl

theorem u3_dms_width_eq (spec : String) (value : α) (plus : Bool) (a r : List Char) (e : spec.toList = a ++ r)
    (h : ∀ c ∈ a, c.toNat < 128) (few : r.length < Rs.loopFuel) (i : Int) (hi : i = a.length) :
    u3_model_width spec value plus i = u3_width value plus r := by
  unfold u3_model_width u3_width
  rw [u3_dms_number spec a r e h few i hi (fun j w => u3_model_precision spec value plus (decide (Rs.getO (Rs.bytes spec) i = some 48)) j w)]
  refine congrArg _ (funext fun w => ?_)
  have z : decide (Rs.getO (Rs.bytes spec) i = some 48) = decide (r.head? = some '0') := decide_eq_decide.2 (u3_dms_at_is spec a r e h i hi '0' (by decide))
  rw [z]
  refine u3_dms_precision_eq spec value plus _ w (a ++ u3_digits r) (u3_after r) ?_ ?_ ?_ _ rfl
  · rw [List.append_assoc, u3_dms_parts, e]
  · intro c hc
    rcases List.mem_append.mp hc with k | k
    · exact h c k
    · have := (u3_dms_digit c).1 (u3_dms_run r c k); omega
  · have := congrArg List.length (u3_dms_parts r); rw [List.length_append] at this; omega

/-- `format_number` reads the format as C does: `%`, `+` or nothing, the digits of a width of at most 1000, `.` and the digits of a precision of at most 1000, one of the letters e, f, g in either case, and nothing after it. Any other format gives nothing. The number is then written, in capitals for a capital letter, with the sign asked, and brought to the width. -/
theorem u3_format_number (spec : String) (value : α) (few : spec.toList.length < Rs.loopFuel) :
    Gen.bin.dms.format_number spec value = u3_printf value spec.toList := by
  rw [u3_dms_shape]
  have at0 : Rs.getO (Rs.bytes spec) 0 = some 37 ↔ spec.toList.head? = some '%' := u3_dms_at_is spec [] spec.toList rfl (by simp) 0 rfl '%' (by decide)
  by_cases q : spec.toList.head? = some '%'
  · rw [ite_eq_right (not_not.mpr (at0.2 q))]
    obtain ⟨r, hr⟩ : ∃ r, spec.toList = '%' :: r := by
      cases p : spec.toList with
      | nil => rw [p] at q; cases q
      | cons c t => rw [p] at q; exact ⟨t, by rw [Option.some.inj q]⟩
    have at1 : Rs.getO (Rs.bytes spec) 1 = some 43 ↔ r.head? = some '+' := u3_dms_at_is spec ['%'] r hr (by simp) 1 rfl '+' (by decide)
    rw [hr] at few ⊢
    by_cases p : r.head? = some '+'
    · rw [ite_eq_left (at1.2 p)]
      obtain ⟨t, rfl⟩ : ∃ t, r = '+' :: t := by
        cases r with
        | nil => cases p
        | cons c t => exact ⟨t, by rw [Option.some.inj p]⟩
      exact u3_dms_width_eq spec value true ['%', '+'] t hr (by simp) (by simp at few; omega) _ rfl
    · rw [ite_eq_right (fun g => p (at1.1 g)), u3_dms_width_eq spec value false ['%'] r hr (by simp) (by simp at few; omega) 1 rfl]
      unfold u3_printf
      split
      · next k => exact absurd (by rw [(List.cons.inj k).2]; rfl) p
      · next k => rw [(List.cons.inj k).2]
      · next k => exact absurd rfl (k r)
  · rw [ite_eq_left (fun g => q (at0.1 g))]
    unfold u3_printf
    split
    · next k => rw [k] at q; exact absurd rfl q
    · next k => rw [k] at q; exact absurd rfl q
    · rfl

/-- The width is kept: whatever `format_number` answers is brought to the width by `u3_filled`, which never gives less than the width. -/
theorem u3_filled_width (zeros : Bool) (width : Int) (body : String) : width ≤ Rs.slen (u3_filled zeros width body) := by
  have rep : ∀ (c : Char) (n : Int), c.toNat < 128 → 0 ≤ n → Rs.slen (Rs.repeatS (String.singleton c) n) = n := by
    intro c n hc hn
    rw [u3_dms_slen]
    have : (Rs.repeatS (String.singleton c) n).toList = List.replicate n.toNat c := by
      unfold Rs.repeatS
      rw [String.toList_join]
      generalize n.toNat = k
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.flatMap_cons, ih, List.replicate_succ]; simp
    rw [this, u3_dms_ascii_size _ (fun d hd => by rw [List.eq_of_mem_replicate hd]; exact hc), List.length_replicate]
    omega
  have app : ∀ a b : String, Rs.slen (a ++ b) = Rs.slen a + Rs.slen b := by intro a b; unfold Rs.slen; rw [String.utf8ByteSize_append]; push_cast; rfl
  unfold u3_filled
  by_cases w : Rs.slen body ≥ width
  · rw [ite_eq_left w]; exact w
  · rw [ite_eq_right w]
    have n0 : 0 ≤ width - Rs.slen body := by omega
    have r0 : Rs.slen (Rs.repeatS "0" (width - Rs.slen body)) = _ := rep '0' _ (by decide) n0
    have r1 : Rs.slen (Rs.repeatS " " (width - Rs.slen body)) = _ := rep ' ' _ (by decide) n0
    split_ifs
    · split
      · next c r q =>
        split_ifs
        · have : body = String.singleton c ++ String.ofList r := by apply String.toList_inj.mp; rw [q]; simp
          rw [app, app, r0]
          conv_rhs => rw [this]
          rw [app]
          omega
        · rw [app, r0]; omega
      · next q =>
        have : body = "" := String.toList_inj.mp q
        subst this
        rw [r0]; show width ≤ width - 0; omega
    · rw [app, r1]; omega

end ProjModel.U3Dms
