import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s01

/-! # `iso19111::factory`: when two names are taken for the same -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

variable {α : Type} [Num α]

theorem toNat_ofNat' {n : ℕ} (h : n < 0xd800) : (Char.ofNat n).toNat = n := by
  have v : n.isValidChar := Or.inl h
  rw [Char.ofNat, dif_pos v]
  show (Char.ofNatAux n v).val.toNat = n
  simp [Char.ofNatAux]

/-- The lower case of a lower case letter is itself. -/
theorem lowerU_idem (c : Char) : Rs.lowerU (Rs.lowerU c) = Rs.lowerU c := by
  have eta : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  generalize hn : c.toNat = n at *
  have key : Rs.lowerU c = c ∨ ∃ m, m < 0xd800 ∧ Rs.lowerU c = Char.ofNat m
      ∧ ¬ (65 ≤ m ∧ m ≤ 90) ∧ ¬ (0xC0 ≤ m ∧ m ≤ 0xDE ∧ m ≠ 0xD7)
      ∧ ¬ (((0x100 ≤ m ∧ m ≤ 0x137) ∨ (0x14A ≤ m ∧ m ≤ 0x177)) ∧ m % 2 = 0 ∧ m ≠ 0x130)
      ∧ ¬ (((0x139 ≤ m ∧ m ≤ 0x148) ∨ (0x179 ≤ m ∧ m ≤ 0x17E)) ∧ m % 2 = 1) := by
    unfold Rs.lowerU
    simp only [hn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
    split_ifs with h1 h2 h3 h4
    · exact .inr ⟨n + 32, by omega, rfl, by omega, by omega, by omega, by omega⟩
    · exact .inr ⟨n + 32, by omega, rfl, by omega, by omega, by omega, by omega⟩
    · exact .inr ⟨n + 1, by omega, rfl, by omega, by omega, by omega, by omega⟩
    · exact .inr ⟨n + 1, by omega, rfl, by omega, by omega, by omega, by omega⟩
    · exact .inl rfl
  rcases key with h | ⟨m, hm, e, a1, a2, a3, a4⟩
  · rw [h]; exact h
  · rw [e]
    unfold Rs.lowerU
    simp only [toNat_ofNat' hm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
    rw [ite_eq_right a1, ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]

/-- The characters a comparison of names skips. -/
def Skipped (c : Char) : Prop :=
  c = ' ' ∨ c = '_' ∨ c = '-' ∨ c = '/' ∨ c = '(' ∨ c = ')' ∨ c = '.' ∨ c = '&' ∨ c = ','
instance : DecidablePred Skipped := fun c => by unfold Skipped; infer_instance

theorem lowerU_of_lt {c : Char} (h : c.toNat < 65) : Rs.lowerU c = c := by
  unfold Rs.lowerU
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Lower case makes no skipped character out of another one. -/
theorem lowerU_skipped (c : Char) (h : Skipped (Rs.lowerU c)) : Skipped c := by
  by_cases hc : c.toNat < 65
  · rwa [lowerU_of_lt hc] at h
  · have low : (Rs.lowerU c).toNat < 65 ∨ Rs.lowerU c = '_' := by
      rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] <;> first | exact .inr rfl | (left; decide)
    have e : Rs.lowerU c = c := by
      unfold Rs.lowerU at low ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at low ⊢
      split_ifs at low ⊢ with h1 h2 h3 h4
      all_goals first
        | rfl
        | (exfalso
           rcases low with low | low
           · rw [toNat_ofNat' (by omega)] at low; omega
           · have := congrArg Char.toNat low
             rw [toNat_ofNat' (by omega)] at this
             have t : '_'.toNat = 95 := by decide
             omega)
    rwa [e] at h

theorem canonical_object_name_spec (name : String) :
    (canonical_object_name (α := α) name).toList = (name.toList.filter fun c => !decide (Skipped c)).map Rs.lowerU := by
  unfold canonical_object_name
  rw [String.toList_ofList]
  simp only [Rs.chars, List.filter_toArray, Skipped]
  simp [Array.toList_flatMap, List.flatMap_singleton']
  induction name.toList with
  | nil => rfl
  | cons c l ih => simp [List.filter_cons]; split_ifs <;> simp_all

/-- What is compared holds no separator and no capital: comparing it again changes nothing. -/
theorem canonical_object_name_idem (name : String) :
    canonical_object_name (α := α) (canonical_object_name (α := α) name) = canonical_object_name (α := α) name := by
  apply String.toList_inj.mp
  rw [canonical_object_name_spec, canonical_object_name_spec]
  induction name.toList with
  | nil => rfl
  | cons c l ih =>
    by_cases h : Skipped c
    · simpa [List.filter_cons, h] using ih
    · have h' : ¬ Skipped (Rs.lowerU c) := fun a => h (lowerU_skipped c a)
      simp only [List.filter_cons, h, h', decide_false, Bool.not_false, ite_true, List.map_cons, lowerU_idem]
      exact congrArg _ ih

/-- `equivalent_object_name` is an equivalence on names. -/
theorem equivalent_object_name_equivalence :
    Equivalence fun a b : String => equivalent_object_name (α := α) a b = true := by
  simp only [equivalent_object_name, decide_eq_true_eq]
  exact ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- A name is the same as what is compared of it. -/
theorem equivalent_to_canonical (name : String) :
    equivalent_object_name (α := α) (canonical_object_name (α := α) name) name = true := by
  simp [equivalent_object_name, canonical_object_name_idem]

/-- A separator anywhere in a name does not change what it is the same as. -/
theorem equivalent_ignores_separator (a b : List Char) (c : Char) (h : Skipped c) :
    equivalent_object_name (α := α) (String.ofList (a ++ c :: b)) (String.ofList (a ++ b)) = true := by
  simp only [equivalent_object_name, decide_eq_true_eq]
  apply String.toList_inj.mp
  rw [canonical_object_name_spec, canonical_object_name_spec]
  simp [List.filter_append, List.filter_cons, h]

/-- What a datum key skips: only space, `_` and `-`. -/
def KeySkipped (c : Char) : Prop := c = ' ' ∨ c = '_' ∨ c = '-'
instance : DecidablePred KeySkipped := fun c => by unfold KeySkipped; infer_instance

theorem canonical_datum_key_spec (name : String) :
    (canonical_datum_key (α := α) name).toList = (name.toList.filter fun c => !decide (KeySkipped c)).map Rs.lowerU := by
  unfold canonical_datum_key
  rw [String.toList_ofList]
  simp only [Rs.chars, List.filter_toArray, KeySkipped]
  simp [Array.toList_flatMap, List.flatMap_singleton']
  induction name.toList with
  | nil => rfl
  | cons c l ih => simp [List.filter_cons]; split_ifs <;> simp_all

/-- Two datum names with the same key are the same object name too: the key is the stricter comparison. -/
theorem datum_key_implies_object_name (a b : String)
    (h : canonical_datum_key (α := α) a = canonical_datum_key (α := α) b) :
    equivalent_object_name (α := α) a b = true := by
  have key : ∀ s : String, (canonical_object_name (α := α) s).toList
      = (canonical_datum_key (α := α) s).toList.filter fun c => !decide (Skipped c) := by
    intro s
    rw [canonical_object_name_spec, canonical_datum_key_spec]
    induction s.toList with
    | nil => rfl
    | cons c l ih =>
      by_cases k : KeySkipped c
      · have s' : Skipped c := by rcases k with k | k | k <;> simp [Skipped, k]
        simpa [List.filter_cons, k, s'] using ih
      · by_cases s' : Skipped c
        · have low : Rs.lowerU c = c := by
            rcases s' with s' | s' | s' | s' | s' | s' | s' | s' | s' <;> subst s' <;> decide
          simp only [List.filter_cons, k, s', decide_true, decide_false, Bool.not_false, Bool.not_true, ite_true,
            List.map_cons, low]
          simpa using ih
        · have h' : ¬ Skipped (Rs.lowerU c) := fun a => s' (lowerU_skipped c a)
          simp only [List.filter_cons, k, s', h', decide_false, Bool.not_false, ite_true, List.map_cons]
          exact congrArg _ ih
  simp only [equivalent_object_name, decide_eq_true_eq]
  exact String.toList_inj.mp (by rw [key, key, h])

/-- `is_ignored_search_char` is the same list of separators. -/
theorem is_ignored_search_char_iff (c : Char) : is_ignored_search_char (α := α) c = true ↔ Skipped c := by
  simp [is_ignored_search_char, Skipped]

/-- A text gets `+type=crs` once: `add_type_crs_if_needed` keeps the text in front and changes nothing the second time. -/
theorem add_type_crs_spec (text : String) :
    add_type_crs_if_needed (α := α) text = text ∨ add_type_crs_if_needed (α := α) text = text ++ " +type=crs" := by
  unfold add_type_crs_if_needed
  dsimp only
  split_ifs <;> simp

theorem locate_isSome_of_infix (p : List Char) (s : List Char) (k : ℕ)
    (h : p <:+: s) : (Rs.locate (fun t => if p.isPrefixOf t then some p.length else none) s k).isSome := by
  induction s generalizing k with
  | nil =>
    have : p = [] := by simpa using h
    subst this; simp [Rs.locate]
  | cons c s ih =>
    unfold Rs.locate
    by_cases hp : p.isPrefixOf (c :: s)
    · simp [hp]
    · simp only [hp]
      have : p <:+: s := by
        rcases List.infix_cons_iff.mp h with h | h
        · exact absurd (List.isPrefixOf_iff_prefix.mpr h) hp
        · exact h
      simpa using ih (k + 1) this

theorem contains_of_infix (s p : String) (h : p.toList <:+: s.toList) : Rs.contains s (Rs.pStr p) = true := by
  have := locate_isSome_of_infix p.toList s.toList 0 h
  unfold Rs.contains Rs.pStr
  simpa [String.length_toList] using this

theorem add_type_crs_idem (text : String) :
    add_type_crs_if_needed (α := α) (add_type_crs_if_needed (α := α) text) = add_type_crs_if_needed (α := α) text := by
  rcases add_type_crs_spec (α := α) text with h | h
  · rw [h]; exact h
  · rw [h]
    have c : Rs.contains (text ++ " +type=crs") (Rs.pStr "type=crs") = true :=
      contains_of_infix _ _ ⟨text.toList ++ [' ', '+'], [], by simp⟩
    unfold add_type_crs_if_needed
    simp [c]

/-- A name always matches itself, whatever the canonical form it is compared with. -/
theorem approximate_name_self (name canonical : String) : approximate_name (α := α) name name canonical = true := by
  simp [approximate_name, contains_of_infix _ _ (List.infix_refl _)]

/-- A name whose canonical form is the one searched matches too. -/
theorem approximate_name_canonical (candidate searched : String) :
    approximate_name (α := α) candidate searched (canonical_search_name (α := α) candidate) = true := by
  simp [approximate_name, contains_of_infix _ _ (List.infix_refl _)]

end ProjModel.Gen.iso19111.factory.M2
