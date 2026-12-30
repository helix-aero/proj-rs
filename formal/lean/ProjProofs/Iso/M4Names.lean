import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt.niche.s00

/-! # The names and keywords of WKT: which ones are the same, which ones are known -/

namespace ProjModel.M4Names

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

/-! ## Names without case -/

theorem ci_eq_iff (a b : String) : wkt_import.ci_eq (α := α) a b = true ↔ Rs.lower a = Rs.lower b := by
  simp [wkt_import.ci_eq, Rs.eqIgnoreCase]

/-- `ci_eq` is an equivalence. -/
theorem m4_ci_eq_equivalence : Equivalence fun a b : String => wkt_import.ci_eq (α := α) a b = true := by
  constructor
  · intro a; rw [ci_eq_iff]
  · intro a b h; rw [ci_eq_iff] at *; exact h.symm
  · intro a b c h k; rw [ci_eq_iff] at *; exact h.trans k

/-- A keyword is found in a list exactly when one entry is equal without case. -/
theorem m4_matches_any (name : String) (l : Array String) :
    wkt_import.matches_any (α := α) name l = true ↔ ∃ k ∈ l, Rs.lower name = Rs.lower k := by
  simp [wkt_import.matches_any, ci_eq_iff, Array.any_eq_true, Array.mem_iff_getElem]

/-- The case of the name does not matter to `is_crs_keyword`. -/
theorem m4_crs_keyword_case (a b : String) (h : Rs.lower a = Rs.lower b) :
    wkt_import.is_crs_keyword (α := α) a = wkt_import.is_crs_keyword (α := α) b := by
  have e : ∀ l, wkt_import.matches_any (α := α) a l = wkt_import.matches_any (α := α) b l := by
    intro l; rw [Bool.eq_iff_iff, m4_matches_any, m4_matches_any, h]
  simp [wkt_import.is_crs_keyword, wkt_import.is_geodetic_keyword, e]

/-- A geodetic keyword is a CRS keyword. -/
theorem m4_geodetic_is_crs (a : String) (h : wkt_import.is_geodetic_keyword (α := α) a = true) :
    wkt_import.is_crs_keyword (α := α) a = true := by
  simp [wkt_import.is_crs_keyword, h]

/-! ## The children of a node -/

/-- `children_named` keeps the children of that name, all of them, and no other. -/
theorem m4_children_named (n c : wkt_import.WktNode) (name : String) :
    c ∈ wkt_import.WktNode.children_named (α := α) n name ↔ c ∈ n.children ∧ Rs.lower c.value = Rs.lower name := by
  simp [wkt_import.WktNode.children_named, ci_eq_iff]

theorem m4_count_named (n : wkt_import.WktNode) (name : String) :
    wkt_import.WktNode.count_named (α := α) n name = (wkt_import.WktNode.children_named (α := α) n name).size := rfl

/-- The child found is a child of the node and bears one of the names. -/
theorem m4_child_found (n c : wkt_import.WktNode) (names : Array String)
    (h : wkt_import.WktNode.child (α := α) n names = some c) :
    c ∈ n.children ∧ ∃ k ∈ names, Rs.lower c.value = Rs.lower k := by
  unfold wkt_import.WktNode.child at h
  have p := Array.find?_some h
  exact ⟨Array.mem_of_find?_eq_some h, (m4_matches_any (α := α) c.value names).mp p⟩

/-- No child is found exactly when no child bears one of the names. -/
theorem m4_child_none (n : wkt_import.WktNode) (names : Array String) :
    wkt_import.WktNode.child (α := α) n names = none ↔
      ∀ c ∈ n.children, ∀ k ∈ names, Rs.lower c.value ≠ Rs.lower k := by
  unfold wkt_import.WktNode.child
  rw [Array.find?_eq_none]
  refine forall₂_congr fun c _ => ?_
  have := m4_matches_any (α := α) c.value names
  unfold wkt_import.matches_any at this
  rw [this]
  push Not
  rfl

/-- `child` with one name finds something exactly when `count_named` is not zero. -/
theorem m4_child_count (n : wkt_import.WktNode) (name : String) :
    (wkt_import.WktNode.child (α := α) n #[name]).isSome = true ↔ 0 < wkt_import.WktNode.count_named (α := α) n name := by
  rw [m4_count_named, ← not_iff_not, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, m4_child_none]
  constructor
  · intro h k
    have k' : 0 < (wkt_import.WktNode.children_named (α := α) n name).size := by exact_mod_cast k
    have := (m4_children_named (α := α) n _ name).mp (Array.getElem_mem k')
    exact h _ this.1 name (by simp) this.2
  · intro h c hc k hk e
    simp only [List.mem_toArray, List.mem_singleton] at hk
    subst hk
    have := (m4_children_named (α := α) n c k).mpr ⟨hc, e⟩
    exact h (by exact_mod_cast Array.size_pos_of_mem this)

/-! ## Names without punctuation -/

/-- `names_match` of the writer is an equivalence. -/
theorem m4_names_match_equivalence : Equivalence fun a b : String => wkt.names_match (α := α) a b = true := by
  constructor
  · intro a; simp [wkt.names_match]
  · intro a b h; simp only [wkt.names_match, decide_eq_true_eq] at *; exact h.symm
  · intro a b c h k; simp only [wkt.names_match, decide_eq_true_eq] at *; exact h.trans k

/-- `same_parameter_name` of the reader is an equivalence. -/
theorem m4_same_parameter_equivalence :
    Equivalence fun a b : String => wkt_import.same_parameter_name (α := α) a b = true := by
  constructor
  · intro a; simp [wkt_import.same_parameter_name]
  · intro a b h; simp only [wkt_import.same_parameter_name, decide_eq_true_eq] at *; exact h.symm
  · intro a b c h k; simp only [wkt_import.same_parameter_name, decide_eq_true_eq] at *; exact h.trans k

/-- `same_parameter_name` compares the names that `canonical_name` gives. -/
theorem m4_same_parameter_canonical (a b : String) : wkt_import.same_parameter_name (α := α) a b = true ↔
    wkt_import.canonical_name (α := α) a = wkt_import.canonical_name (α := α) b := by
  simp only [wkt_import.same_parameter_name, wkt_import.canonical_name, decide_eq_true_eq]

/-- An ASCII character that is neither letter nor digit, put anywhere in a name, does not change its canonical name. -/
theorem m4_canonical_ignores (l r : List Char) (c : Char) (h : Rs.isAlnum (Rs.cp c) = false) :
    wkt_import.canonical_name (α := α) (String.ofList (l ++ c :: r)) =
      wkt_import.canonical_name (α := α) (String.ofList (l ++ r)) := by
  simp [wkt_import.canonical_name, Rs.chars, List.filter_append, h]

/-- Each of space, `_`, `-`, `/`, `{`, `}`, put anywhere in a name, does not change its canonical name in the writer. -/
theorem m4_writer_canonical_ignores (l r : List Char) (c : Char) (h : c ∈ [' ', '_', '-', '/', '{', '}']) :
    wkt.canonical_name (α := α) (String.ofList (l ++ c :: r)) =
      wkt.canonical_name (α := α) (String.ofList (l ++ r)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wkt.canonical_name, Rs.chars, List.filter_append]

/-! ## Texts of digits -/

/-- A code written without quotes is a non-empty run of digits. -/
theorem m4_integer_code (s : String) : wkt.is_integer_code (α := α) s = true ↔
    s ≠ "" ∧ ∀ c ∈ s.toList, Rs.isDigit (Rs.cp c) = true := by
  simp [wkt.is_integer_code, Rs.chars]

/-- An integer code is also a number token. -/
theorem m4_integer_is_number (s : String) (h : wkt.is_integer_code (α := α) s = true) :
    wkt.is_number_token (α := α) s = true := by
  rw [m4_integer_code] at h
  simp only [wkt.is_number_token, Rs.chars, Bool.and_eq_true, Bool.not_eq_true', List.all_toArray, List.all_eq_true]
  refine ⟨by simpa [String.isEmpty_iff] using h.1, fun c hc => ?_⟩
  simp [h.2 c hc]

/-- No identifier is announced exactly when the code is the empty text. -/
theorem m4_node_from_text (s : String) : wkt.node_from_text (α := α) s = wkt.NodeId.Absent ↔ s = "" := by
  unfold wkt.node_from_text
  by_cases h : s.isEmpty = true
  · simp [String.isEmpty_iff.mp h]
  · simp only [h]
    have : s ≠ "" := fun e => h (by simp [e])
    simp [this]

theorem m4_has_code (s : String) : wkt.has_code (α := α) s = true ↔ s ≠ "" ∧ s ≠ "0" := by
  simp [wkt.has_code]

/-- The two tests of a date agree on every text without a space. -/
theorem m4_iso_8601 (s : String) : wkt.is_iso_8601 (α := α) s = true ↔
    wkt.niche.is_iso_8601 (α := α) s = true ∧ Rs.contains s (Rs.pChar ' ') = false := by
  unfold wkt.is_iso_8601 wkt.niche.is_iso_8601 Rs.startsWith Rs.getO Rs.chars
  cases s.toList with
  | nil => simp [Rs.pFn]
  | cons c l =>
    by_cases h : Rs.isDigit (Rs.cp c) = true <;> simp [Rs.pFn, h]

end ProjModel.M4Names
