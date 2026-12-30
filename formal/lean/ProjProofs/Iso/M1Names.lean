import ProjProofs.Iso.ModelAxisEquiv
import ProjProofs.Iso.Equiv

/-! # `iso19111::equiv`: the text rules under the comparison of names -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC

/-- Two names are the same exactly when their ASCII lower case is: an equivalence relation. -/
theorem m1_same_name_iff (a b : String) : same_name (α := ℝ) a b = true ↔ Rs.lower a = Rs.lower b := by
  simp [same_name, Rs.eqIgnoreCase]

theorem m1_same_name_trans (a b c : String) (h : same_name (α := ℝ) a b = true) (k : same_name (α := ℝ) b c = true) :
    same_name (α := ℝ) a c = true := by
  rw [m1_same_name_iff] at *; exact h.trans k

/-- An accent is folded once: what it becomes is one of `a e i o c`, which has none, and is no character that the comparison skips. -/
theorem m1_accent_once (ch r : Char) (h : accent_ascii (α := ℝ) ch = some r) :
    r ∈ ['a', 'e', 'i', 'o', 'c'] ∧ accent_ascii (α := ℝ) r = none ∧ is_ignored_char (α := ℝ) r = false := by
  unfold accent_ascii at h
  simp only [id_run, id_pure, id_bind] at h
  split at h <;> first | (cases h; decide) | cases h

/-- ASCII characters are left alone. -/
theorem m1_accent_ascii (ch : Char) (h : ch.toNat < 128) : accent_ascii (α := ℝ) ch = none := by
  cases e : accent_ascii (α := ℝ) ch with
  | none => rfl
  | some r =>
    exfalso
    unfold accent_ascii at e
    simp only [id_run, id_pure, id_bind] at e
    split at e <;> first | (revert h; decide) | cases e

/-- A character that the comparison skips is none of those it reads: no digit, no accent, the same in lower case. -/
theorem m1_ignored (ch : Char) (h : is_ignored_char (α := ℝ) ch = true) :
    Rs.isDigit (Rs.cp ch) = false ∧ accent_ascii (α := ℝ) ch = none ∧ lower_ascii (α := ℝ) ch = ch := by
  simp only [is_ignored_char, decide_eq_true_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- The lower case of a lower case is itself. -/
theorem m1_lower_idem (ch : Char) : lower_ascii (α := ℝ) (lower_ascii (α := ℝ) ch) = lower_ascii (α := ℝ) ch := by
  unfold lower_ascii Rs.lowerC Rs.cp Rs.isUpper
  by_cases h : 65 ≤ (ch.toNat : ℤ) ∧ (ch.toNat : ℤ) ≤ 90
  · obtain ⟨h1, h2⟩ := h
    have a : 65 ≤ ch.toNat := by omega
    have b : ch.toNat ≤ 90 := by omega
    obtain ⟨n, a, b, rfl⟩ : ∃ n, 65 ≤ n ∧ n ≤ 90 ∧ ch = Char.ofNat n := ⟨ch.toNat, a, b, (Char.ofNat_toNat ch).symm⟩
    clear h1 h2
    interval_cases n <;> decide
  · have : (decide (65 ≤ (ch.toNat : ℤ)) && decide ((ch.toNat : ℤ) ≤ 90)) = false := by
      simpa using h
    simp only [this, Bool.false_eq_true, if_false]

/-- A digit is found only at an index of the text. -/
theorem m1_digit_at (a : Array Char) (i : ℤ) : is_digit_at (α := ℝ) a i = true ↔
    ∃ h : i.toNat < a.size, Rs.isDigit (Rs.cp a[i.toNat]) = true := by
  unfold is_digit_at Rs.getO
  by_cases h : i.toNat < a.size
  · simp [h]
  · simp [h, Array.getElem?_eq_none (not_lt.mp h)]

/-- Nothing comes before the first character; elsewhere it is the character just before that is tested. -/
theorem m1_preceded (a : Array Char) (i : ℤ) (t : Char → Bool) : preceded_by (α := ℝ) a i t = true ↔
    0 < i ∧ ∃ h : (i - 1).toNat < a.size, t a[(i - 1).toNat] = true := by
  unfold preceded_by Rs.getO
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  generalize (i - 1).toNat = k
  by_cases h : k < a.size
  · simp [h]
  · simp [h, Array.getElem?_eq_none (not_lt.mp h)]

/-- A word is found only where it fits: from an index of the text on, its last letter is still in the text. -/
theorem m1_matches_fits (a : Array Char) (i : ℤ) (w : String) (_ : 0 ≤ i) (hw : 0 < (Rs.chars w).size)
    (h : matches_at (α := ℝ) a i w = true) : i + (Rs.chars w).size ≤ a.size := by
  have := matches_lt a i w ((Rs.chars w).size - 1) (by omega) h
  omega

/-- The end of a word `north` or `south` is jumped over without leaving the text. -/
theorem m1_shorten_inside (ch : Char) (a : Array Char) (i : ℤ) (w : String) (hi : 0 ≤ i) (hl : Rs.slen w = (Rs.chars w).size)
    (hw : 0 < (Rs.chars w).size) (h : (shorten_word (α := ℝ) ch a i w).1 = true) :
    i ≤ (shorten_word (α := ℝ) ch a i w).2 ∧ (shorten_word (α := ℝ) ch a i w).2 < a.size := by
  unfold shorten_word at h ⊢
  simp only [id_run, id_pure, id_bind] at h ⊢
  split_ifs at h ⊢ with c
  · have := m1_matches_fits a i w hi hw c.2
    simp only [hl]; omega

/-- A word `zone` or `height` is skipped whole, at most up to the end of the text. -/
theorem m1_skip_inside (ch : Char) (a : Array Char) (i : ℤ) (w : String) (hi : 0 ≤ i) (hl : Rs.slen w = (Rs.chars w).size)
    (hw : 0 < (Rs.chars w).size) (h : (skip_word (α := ℝ) ch a i w).1 = true) :
    i < (skip_word (α := ℝ) ch a i w).2 ∧ (skip_word (α := ℝ) ch a i w).2 ≤ a.size := by
  unfold skip_word at h ⊢
  simp only [id_run, id_pure, id_bind] at h ⊢
  split_ifs at h ⊢ with c
  · have := m1_matches_fits a i w hi hw c.2
    simp only [hl]; omega

/-- A word that is not found does not move the index. -/
theorem m1_word_absent (ch : Char) (a : Array Char) (i : ℤ) (w : String) :
    ((skip_word (α := ℝ) ch a i w).1 = false → (skip_word (α := ℝ) ch a i w).2 = i) ∧
    ((shorten_word (α := ℝ) ch a i w).1 = false → (shorten_word (α := ℝ) ch a i w).2 = i) := by
  unfold skip_word shorten_word
  simp only [id_run, id_pure, id_bind]
  constructor <;> split_ifs <;> simp

/-- The four words used have one byte per letter, so the two lemmas above hold of them. -/
theorem m1_words : ∀ w ∈ ["zone", "height", "north", "south"], Rs.slen w = (Rs.chars w).size ∧ 0 < (Rs.chars w).size := by
  decide

/-- In the strict comparison the rule for aliases plays no part. -/
theorem m1_names_strict (a b : String) (f g : String → String → Bool) :
    names_equivalent_with (α := ℝ) a b .Strict f = names_equivalent_with (α := ℝ) a b .Strict g := by
  rw [names_strict, names_strict]

/-- Outside the strict one: the loose comparison, the alias rule, or `unknown` against `unnamed`. -/
theorem m1_names_loose (a b : String) (c : Equivalence) (hc : c ≠ .Strict) (f : String → String → Bool) :
    names_equivalent_with (α := ℝ) a b c f = true ↔ equivalent_name_bigger_differences (α := ℝ) a b = true ∨ f a b = true ∨
      (a = "unknown" ∧ b = "unnamed") ∨ (a = "unnamed" ∧ b = "unknown") := by
  unfold names_equivalent_with
  simp only [id_run, id_pure, hc, if_false, Bool.or_eq_true, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · intro h
    split at h
    · rename_i e; cases e; exact .inl ⟨rfl, rfl⟩
    · rename_i e; cases e; exact .inr ⟨rfl, rfl⟩
    · cases h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

/-- An object has its own name in every criterion. -/
theorem m1_object_name_refl (a : String) (c : Equivalence) (h : a.toList.length < 400000) : object_name_equivalent (α := ℝ) a a c = true := by
  by_cases hc : c = .Strict
  · subst hc; unfold object_name_equivalent; rw [names_strict]; exact same_name_refl a
  · unfold object_name_equivalent
    rw [m1_names_loose a a c hc]
    exact .inl (equivalent_name_with_refl a _ h)

/-- For an object that is not a datum no alias is tried. -/
theorem m1_object_name_loose (a b : String) (c : Equivalence) (hc : c ≠ .Strict) : object_name_equivalent (α := ℝ) a b c = true ↔
    equivalent_name_bigger_differences (α := ℝ) a b = true ∨ (a = "unknown" ∧ b = "unnamed") ∨ (a = "unnamed" ∧ b = "unknown") := by
  unfold object_name_equivalent
  rw [m1_names_loose a b c hc]
  simp [never_alias]

/-- A deformation model is compared only with another one. -/
theorem m1_models (a b : Option String) : (a = none ∨ b = none → models_equivalent (α := ℝ) a b = true) ∧
    ∀ x y, a = some x → b = some y → models_equivalent (α := ℝ) a b = equivalent_name_bigger_differences (α := ℝ) x y := by
  constructor
  · rintro (rfl | rfl)
    · rfl
    · cases a <;> rfl
  · rintro x y rfl rfl; rfl

/-- The spherical methods come in two pairs, EPSG 1027 with 9820 and 1029 with 1028, in both orders; none goes with itself. -/
theorem m1_spherical_pair (a b : String) : spherical_method_pair (α := ℝ) a b = true ↔
    (a, b) ∈ [("1027", "9820"), ("9820", "1027"), ("1029", "1028"), ("1028", "1029")] := by
  unfold spherical_method_pair
  constructor
  · intro h
    split at h
    all_goals first | (rename_i e; cases e; simp) | cases h
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem m1_spherical_pair_comm (a b : String) : spherical_method_pair (α := ℝ) a b = spherical_method_pair (α := ℝ) b a := by
  rw [Bool.eq_iff_iff, m1_spherical_pair, m1_spherical_pair]
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  tauto

/-- Two epochs are the same when both are absent or both are given and equal. -/
theorem m1_same_epoch (a b : Option ℝ) : same_epoch a b = true ↔ a = b := by
  unfold same_epoch
  cases a <;> cases b <;> simp

/-- A text starts with itself and with nothing, whatever the case. -/
theorem m1_starts_with (t : String) : starts_with_ci (α := ℝ) t t = true ∧ starts_with_ci (α := ℝ) t "" = true := by
  have e : Rs.slen t = (Rs.bytes t).size := by simp [Rs.slen, Rs.bytes]
  constructor
  · unfold starts_with_ci
    simp only [e]
    simp [Rs.slice]
  · unfold starts_with_ci
    simp [Rs.slice, Rs.slen, Rs.bytes]

end ProjModel.Gen.iso19111.equiv
