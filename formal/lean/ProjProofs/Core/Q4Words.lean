import ProjProofs.LemmasC
import ProjProofs.Iso.M8Names
import ProjModel.Gen.info.s00
import ProjModel.Gen.crs.s00

/-! # Small functions of texts: comments, dictionary references, words of a definition

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Words

open LotC M8Names

variable {α : Type} [Num α]

/-! ## Search and trim -/

theorem q4_locate_char (c : Char) (a b : List Char) (ha : c ∉ a) (k : ℕ) :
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

theorem q4_locate_no_char (c : Char) (a : List Char) (ha : c ∉ a) (k : ℕ) : Rs.locate (Rs.pChar c) a k = none := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons x a ih =>
    have hc : x ≠ c := fun e => ha (by simp [e])
    rw [Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hc, ite_false]
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rwa [Rs.pChar] at this

/-- A letter of a text cuts it in two, at its first place. -/
theorem q4_first_place {c : Char} {l : List Char} (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a := by
  exact List.eq_append_cons_of_mem h

theorem q4_contains_char (s : String) (c : Char) : Rs.contains s (Rs.pChar c) = true ↔ c ∈ s.toList := by
  unfold Rs.contains
  constructor
  · intro h
    by_contra hc
    rw [q4_locate_no_char c _ hc] at h; cases h
  · intro h
    obtain ⟨a, b, e, ha⟩ := q4_first_place h
    rw [e, q4_locate_char c a b ha]; rfl

/-- What is before the first `c`. -/
theorem q4_piece (s : String) (c : Char) : Rs.getO (Rs.split s (Rs.pChar c)) 0 = some (String.ofList (s.toList.takeWhile (· != c))) := by
  by_cases h : c ∈ s.toList
  · obtain ⟨a, b, e, ha⟩ := q4_first_place h
    have ht : s.toList.takeWhile (· != c) = a := by
      rw [e, List.takeWhile_append_of_pos (by intro x hx; simp; rintro rfl; exact ha hx)]
      simp
    have hl : s.length = (a.length + b.length) + 1 := by rw [← String.length_toList, e]; simp; omega
    unfold Rs.split
    rw [hl, Rs.splitGo, e, q4_locate_char c a b ha]
    rw [e] at ht; rw [ht]; simp [Rs.getO]
  · have ht : s.toList.takeWhile (· != c) = s.toList := by
      rw [List.takeWhile_eq_self_iff]; intro x hx; simp; rintro rfl; exact h hx
    rw [ht]
    unfold Rs.split
    cases s.length with
    | zero => rfl
    | succ n => rw [Rs.splitGo, q4_locate_no_char c _ h]; rfl

theorem q4_strip_front (f : Char → Bool) (n : ℕ) (l : List Char) (h : l.length ≤ n) : Rs.stripFront (Rs.pFn f) n l = l.dropWhile f := by
  induction n generalizing l with
  | zero => rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons c t =>
      rw [Rs.stripFront]
      by_cases hc : f c = true
      · simp only [Rs.pFn, hc, ite_true, List.drop_succ_cons, List.drop_zero, List.dropWhile_cons]
        exact ih t (by simpa using h)
      · simp [Rs.pFn, hc, List.dropWhile_cons]

theorem q4_strip_last (f : Char → Bool) (l : List Char) (c : Char) :
    Rs.stripSuffix (String.ofList (l ++ [c])) (Rs.pFn f) = if f c = true then some (String.ofList l) else none := by
  unfold Rs.stripSuffix
  have hl : (String.ofList (l ++ [c])).length = l.length + 1 := by rw [← String.length_toList]; simp
  have hp : ∀ k, (Rs.pFn f ((String.ofList (l ++ [c])).toList.drop k) == some ((String.ofList (l ++ [c])).length - k)) = true ↔ k = l.length ∧ f c = true := by
    intro k
    rw [hl, String.toList_ofList, beq_iff_eq]
    constructor
    · intro h
      rcases lt_trichotomy k l.length with hk | hk | hk
      · rw [List.drop_append_of_le_length hk.le] at h
        cases e : l.drop k with
        | nil => have := congrArg List.length e; simp at this; omega
        | cons x t =>
          rw [e] at h; simp only [List.cons_append, Rs.pFn] at h
          split at h
          · have := Option.some.inj h; omega
          · cases h
      · subst hk
        rw [List.drop_left' rfl] at h; simp only [Rs.pFn] at h
        split at h
        · next q => exact ⟨rfl, q⟩
        · cases h
      · rw [List.drop_of_length_le (by simp; omega)] at h; cases h
    · rintro ⟨rfl, hc⟩
      rw [List.drop_left' rfl]; simp [Rs.pFn, hc]
  by_cases hc : f c = true
  · rw [ite_eq_left hc]
    have : (List.range ((String.ofList (l ++ [c])).length + 1)).find? (fun k => Rs.pFn f ((String.ofList (l ++ [c])).toList.drop k) == some ((String.ofList (l ++ [c])).length - k)) = some l.length := by
      rw [List.find?_range_eq_some]
      refine ⟨(hp _).2 ⟨rfl, hc⟩, by rw [List.mem_range, hl]; omega, fun j hj => ?_⟩
      rw [Bool.not_eq_true', ← Bool.not_eq_true, hp]; rintro ⟨rfl, _⟩; exact lt_irrefl _ hj
    rw [this]; simp
  · rw [ite_eq_right hc, List.find?_eq_none.2 (fun k _ h => hc ((hp k).1 h).2)]; rfl

theorem q4_trim_end (f : Char → Bool) (n : ℕ) (l : List Char) (h : l.length ≤ n) :
    Rs.trimEndMatches.go (Rs.pFn f) n (String.ofList l) = String.ofList (l.reverse.dropWhile f).reverse := by
  induction n generalizing l with
  | zero => rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; rfl
  | succ n ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨t, c, rfl⟩
    · rw [Rs.trimEndMatches.go]; rfl
    · rw [Rs.trimEndMatches.go, List.concat_eq_append, q4_strip_last]
      by_cases hc : f c = true
      · simp only [hc, ite_true, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.dropWhile_cons]
        rw [ite_eq_left (by rw [← String.length_toList, ← String.length_toList]; simp)]
        exact ih t (by simp at h; omega)
      · simp [hc, List.dropWhile_cons]

/-- `trim_matches` of a set of letters: what is left when they are dropped at both ends. -/
theorem q4_trim_matches (f : Char → Bool) (s : String) : Rs.trimMatches s (Rs.pFn f) =
    String.ofList (((s.toList.dropWhile f).reverse.dropWhile f).reverse) := by
  unfold Rs.trimMatches Rs.trimEndMatches Rs.trimStartMatches
  rw [q4_strip_front f _ _ (by rw [String.length_toList])]
  exact q4_trim_end f _ _ (by rw [← String.length_toList]; simp)

theorem q4_dropWhile_head {β : Type} (f : β → Bool) (l : List β) (x : β) (h : (l.dropWhile f).head? = some x) : f x = false := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · exact ih h
    · next q => cases h; simpa using q

/-- A line of an init file, read by `crs` or by `info`: both cut the comment and trim blanks and `;` the same way. What is left is a
run of the letters of the line, holds no `#`, and has neither a blank nor a `;` at its ends. -/
theorem q4_init_line (line : String) : Gen.info.chomp (α := α) line = Gen.crs.chomp_init_line (α := α) line ∧
    (Gen.info.chomp (α := α) line).toList <:+: line.toList ∧ '#' ∉ (Gen.info.chomp (α := α) line).toList ∧
      ∀ c, ((Gen.info.chomp (α := α) line).toList.head? = some c ∨ (Gen.info.chomp (α := α) line).toList.getLast? = some c) → Rs.isWs c = false ∧ c ≠ ';' := by
  have e : Gen.info.chomp (α := α) line = Rs.trimMatches (String.ofList (line.toList.takeWhile (· != '#'))) (Rs.pFn fun c => Rs.isWs c || decide (c = ';')) := by
    unfold Gen.info.chomp; rw [q4_piece]; rfl
  refine ⟨by rw [e]; unfold Gen.crs.chomp_init_line; rw [q4_piece]; rfl, ?_⟩
  rw [e, q4_trim_matches, String.toList_ofList, String.toList_ofList]
  set f : Char → Bool := fun c => Rs.isWs c || decide (c = ';')
  set t := line.toList.takeWhile (· != '#')
  have s1 : ((t.dropWhile f).reverse.dropWhile f).reverse <+: t.dropWhile f := by
    rw [← List.reverse_suffix, List.reverse_reverse]; exact List.dropWhile_suffix f
  have s2 : t.dropWhile f <:+ t := List.dropWhile_suffix f
  have s3 : t <+: line.toList := List.takeWhile_prefix _
  have hf : ∀ c, f c = false → Rs.isWs c = false ∧ c ≠ ';' := by
    intro c h; simpa [f] using h
  refine ⟨(s1.isInfix.trans s2.isInfix).trans s3.isInfix, fun h => ?_, ?_⟩
  · have := List.mem_takeWhile_imp (s2.subset (s1.subset h)); simp at this
  · rintro c (h | h)
    · obtain ⟨r, hr⟩ := s1
      refine hf c (q4_dropWhile_head f t c ?_)
      rw [← hr, List.head?_append, h]; rfl
    · rw [List.getLast?_reverse] at h
      exact hf c (q4_dropWhile_head f _ c h)

/-! ## Dictionary references -/

theorem q4_upper_ascii (c : Char) (h : Rs.isUpper (Rs.cp c) = true) : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
  unfold Rs.isUpper Rs.cp at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  omega

theorem q4_lower_colon (c : Char) : Rs.lowerC c = ':' ↔ c = ':' := by
  unfold Rs.lowerC
  split
  · next h =>
    have := q4_upper_ascii c h
    constructor
    · intro e
      have e' := congrArg Char.toNat e
      rw [Char.toNat_ofNat] at e'
      split at e'
      · have : (':' : Char).toNat = 58 := rfl
        omega
      · next g => exact absurd (Or.inl (by omega)) g
    · rintro rfl; have : (':' : Char).toNat = 58 := rfl
      omega
  · rfl

/-- `FILE:SECTION` names a file of the disk exactly when the file is not one of the three written in the database, in any case. -/
theorem q4_is_dictionary_spec (s : String) : Gen.crs.is_dictionary_spec (α := α) s = true ↔
    ∃ f r : String, s = f ++ ":" ++ r ∧ ':' ∉ f.toList ∧ Rs.lower f ≠ "epsg" ∧ Rs.lower f ≠ "ignf" ∧ Rs.lower f ≠ "nad27" := by
  have low : ∀ (a b : List Char), ':' ∉ a → ∀ w : List Char, ':' ∉ w →
      ((w ++ [':']) <+: (a ++ ':' :: b).map Rs.lowerC ↔ a.map Rs.lowerC = w) := by
    intro a b ha w hw
    have ha' : ':' ∉ a.map Rs.lowerC := by
      intro h; obtain ⟨c, h1, h2⟩ := List.mem_map.1 h; exact ha ((q4_lower_colon c).1 h2 ▸ h1)
    rw [List.map_append, List.map_cons, show Rs.lowerC ':' = ':' by decide]
    constructor
    · rintro ⟨t, ht⟩
      rw [List.append_assoc, List.singleton_append] at ht
      have cut : ∀ x y : List Char, ':' ∉ x → (x ++ ':' :: y).takeWhile (· != ':') = x := by
        intro x y hx
        rw [List.takeWhile_append_of_pos (by intro c hc; simp; rintro rfl; exact hx hc)]; simp
      have := congrArg (List.takeWhile (· != ':')) ht
      rw [cut _ _ hw, cut _ _ ha'] at this; exact this.symm
    · intro e; rw [e]; exact ⟨b.map Rs.lowerC, by simp⟩
  have pre : ∀ (f r w : String), ':' ∉ f.toList → ':' ∉ w.toList → (Rs.startsWith (Rs.lower (f ++ ":" ++ r)) (Rs.pStr (w ++ ":")) = true ↔ Rs.lower f = w) := by
    intro f r w hf hw
    rw [startsWith_iff]
    have := low f.toList r.toList hf w.toList hw
    unfold Rs.lower
    rw [String.toList_ofList, show (w ++ ":").toList = w.toList ++ [':'] by simp, show (f ++ ":" ++ r).toList = f.toList ++ ':' :: r.toList by simp, this,
      ← String.toList_inj, String.toList_ofList]
  unfold Gen.crs.is_dictionary_spec
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, q4_contains_char]
  constructor
  · rintro ⟨⟨⟨h, h1⟩, h2⟩, h3⟩
    obtain ⟨a, b, e, ha⟩ := q4_first_place h
    have hs : s = String.ofList a ++ ":" ++ String.ofList b := by rw [← String.toList_inj, e]; simp
    have hf : ':' ∉ (String.ofList a).toList := by rwa [String.toList_ofList]
    rw [hs] at h1 h2 h3
    exact ⟨_, _, hs, hf, fun q => h1 ((pre _ _ "epsg" hf (by decide)).2 q), fun q => h2 ((pre _ _ "ignf" hf (by decide)).2 q),
      fun q => h3 ((pre _ _ "nad27" hf (by decide)).2 q)⟩
  · rintro ⟨f, r, rfl, hf, h1, h2, h3⟩
    exact ⟨⟨⟨by simp, fun q => h1 ((pre _ _ "epsg" hf (by decide)).1 q)⟩, fun q => h2 ((pre _ _ "ignf" hf (by decide)).1 q)⟩,
      fun q => h3 ((pre _ _ "nad27" hf (by decide)).1 q)⟩

theorem q4_strip_plus (w : String) : (Rs.stripPrefix w (Rs.pChar '+')).getD w = String.ofList (match w.toList with | '+' :: t => t | t => t) := by
  unfold Rs.stripPrefix
  cases h : w.toList with
  | nil => rw [← String.toList_inj]; simp [Rs.pChar, Rs.pFn, h]
  | cons c t =>
    by_cases hc : c = '+'
    · subst hc; simp [Rs.pChar, Rs.pFn]
    · have : (match c :: t with | '+' :: t => t | t => t) = c :: t := by split <;> simp_all
      rw [this, show String.ofList (c :: t) = w by rw [← h]; simp]; simp [Rs.pChar, Rs.pFn, hc]

/-- A word loses one leading `+`, no more; a word without one is left as it is. -/
theorem q4_bare (w : String) : Gen.crs.bare (α := α) ("+" ++ w) = w ∧ (w.toList.head? ≠ some '+' → Gen.crs.bare (α := α) w = w) := by
  unfold Gen.crs.bare
  refine ⟨by rw [q4_strip_plus]; simp, fun h => ?_⟩
  rw [q4_strip_plus]
  split
  · next q => rw [q] at h; simp at h
  · simp

/-- The dictionary a word names: `init=FILE:SECTION` or `+init=FILE:SECTION`, for a file that is on the disk, and nothing else. -/
theorem q4_dictionary_spec (w s : String) : Gen.crs.dictionary_spec (α := α) w = some s ↔
    (w = "init=" ++ s ∨ w = "+init=" ++ s) ∧ Gen.crs.is_dictionary_spec (α := α) s = true := by
  have strip : ∀ v : String, Rs.stripPrefix v (Rs.pStr "init=") = some s ↔ v = "init=" ++ s := by
    intro v
    constructor
    · intro h
      by_cases q : "init=".toList <+: v.toList
      · obtain ⟨t, ht⟩ := q
        have e : v = "init=" ++ String.ofList t := by rw [← String.toList_inj, ← ht]; simp
        rw [e, stripPrefix_append] at h; cases h; exact e
      · rw [stripPrefix_none _ _ q] at h; cases h
    · rintro rfl; exact stripPrefix_append _ _
  unfold Gen.crs.dictionary_spec
  rw [Option.filter_eq_some_iff, strip]
  have hb : Gen.crs.bare (α := α) w = "init=" ++ s ↔ (w = "init=" ++ s ∨ w = "+init=" ++ s) := by
    unfold Gen.crs.bare; rw [q4_strip_plus]
    constructor
    · intro h
      split at h
      · next q => right; rw [← String.toList_inj, q]; have := congrArg String.toList h; simp at this; rw [this]; simp
      · left; simpa using h
    · rintro (rfl | rfl) <;> (rw [← String.toList_inj]; simp)
  rw [hb]

/-! ## Words of a definition -/

/-- A step is inverted when `inv` is there an odd number of times; the order of the words does not matter. -/
theorem q4_is_inverted (a b : Array String) : Gen.crs.is_inverted (α := α) (a ++ b) = (Gen.crs.is_inverted (α := α) a ^^ Gen.crs.is_inverted (α := α) b) ∧
    Gen.crs.is_inverted (α := α) (a ++ b) = Gen.crs.is_inverted (α := α) (b ++ a) ∧ Gen.crs.is_inverted (α := α) #["+inv"] = true ∧
      Gen.crs.is_inverted (α := α) #[] = false := by
  have key : ∀ w : Array String, Gen.crs.is_inverted (α := α) w = decide ((w.toList.filter fun word => decide (Gen.crs.bare (α := α) word = "inv")).length % 2 = 1) := by
    intro w; unfold Gen.crs.is_inverted
    rw [decide_eq_decide, ← Array.length_toList, Array.toList_filter]
    generalize (w.toList.filter _).length = n
    show Int.tmod (n : Int) 2 = 1 ↔ _
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have x : ∀ a b : Array String, Gen.crs.is_inverted (α := α) (a ++ b) = (Gen.crs.is_inverted (α := α) a ^^ Gen.crs.is_inverted (α := α) b) := by
    intro a b
    rw [key, key, key, Array.toList_append, List.filter_append, List.length_append]
    generalize (a.toList.filter _).length = n
    generalize (b.toList.filter _).length = m
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rcases Nat.mod_two_eq_zero_or_one m with h' | h' <;> simp [Nat.add_mod, h, h']
  refine ⟨x a b, by rw [x, x, Bool.xor_comm], ?_, by rw [key]; simp⟩
  rw [key, List.filter_singleton, show "+inv" = "+" ++ "inv" from rfl, (q4_bare "inv").1]; simp

/-- The words that give the shape of the Earth: those whose key, before `=`, is one of the nine. -/
theorem q4_is_ellipsoid_key (key value : String) (h : '=' ∉ key.toList) : Gen.crs.is_ellipsoid_key (α := α) (key ++ "=" ++ value) = true ↔
    key ∈ ["ellps", "datum", "a", "b", "rf", "f", "es", "e", "R"] := by
  have e : (key ++ "=" ++ value).toList.takeWhile (· != '=') = key.toList := by
    rw [show (key ++ "=" ++ value).toList = key.toList ++ '=' :: value.toList by simp,
      List.takeWhile_append_of_pos (by intro x hx; simp; rintro rfl; exact h hx)]
    simp
  unfold Gen.crs.is_ellipsoid_key
  rw [q4_piece, e, String.ofList_toList]
  simp only [Option.getD_some]
  split <;> simp_all

end ProjModel.Q4Words
