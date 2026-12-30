import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.models.grid.s00
import ProjModel.Gen.projections.models.tinshift.s00

/-! # The extension of a file: the folder it is in does not count -/

namespace ProjModel.Gen.projections.Q5Suffix

open ProjModel ProjModel.Gen.projections

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-- `/` or `\`. -/
def q5_sep (c : Char) : Bool := #['/', '\\'].contains c

theorem q5_step (c : Char) (l : List Char) (k : ℕ) : Rs.locate (Rs.pAny #['/', '\\']) (c :: l) k =
    if q5_sep c = true then some (k, 1) else Rs.locate (Rs.pAny #['/', '\\']) l (k + 1) := by
  rw [Rs.locate.eq_def]
  have : Rs.pAny #['/', '\\'] (c :: l) = if q5_sep c = true then some 1 else none := rfl
  simp only [this]
  by_cases e : q5_sep c = true <;> simp [e]

theorem q5_locate_none (l : List Char) (h : ∀ c ∈ l, q5_sep c = false) : ∀ k, Rs.locate (Rs.pAny #['/', '\\']) l k = none := by
  induction l with
  | nil => intro k; rw [Rs.locate.eq_def]; rfl
  | cons c l ih =>
    intro k
    rw [q5_step, if_neg (by simp [h c (by simp)])]
    exact ih (fun c m => h c (by simp [m])) (k + 1)

theorem q5_locate_some (l b : List Char) (s : Char) (hs : q5_sep s = true) : ∀ k, ∃ j, Rs.locate (Rs.pAny #['/', '\\']) (l ++ s :: b) k = some (k + j, 1) ∧
    j ≤ l.length := by
  induction l with
  | nil => intro k; exact ⟨0, by rw [List.nil_append, q5_step, if_pos hs]; rfl, le_refl _⟩
  | cons c l ih =>
    intro k
    rw [List.cons_append, q5_step]
    by_cases e : q5_sep c = true
    · exact ⟨0, by rw [if_pos e]; rfl, by simp⟩
    · obtain ⟨j, h, hj⟩ := ih (k + 1)
      refine ⟨j + 1, by rw [if_neg e, h, show k + 1 + j = k + (j + 1) by omega], ?_⟩
      rw [List.length_cons]; omega

/-- The last part of a path is what follows its last separator. -/
theorem q5_last (n : ℕ) : ∀ (l b : List Char) (s : Char), q5_sep s = true → (∀ c ∈ b, q5_sep c = false) → l.length < n →
    (Rs.splitGo (Rs.pAny #['/', '\\']) n (l ++ s :: b)).getLast? = some (String.ofList b) := by
  have bare : ∀ n (b : List Char), (∀ c ∈ b, q5_sep c = false) → Rs.splitGo (Rs.pAny #['/', '\\']) n b = [String.ofList b] := by
    intro n b hb
    cases n with
    | zero => rfl
    | succ n => rw [Rs.splitGo, q5_locate_none b hb]
  induction n with
  | zero => intro l b s _ _ h; omega
  | succ n ih =>
    intro l b s hs hb hl
    obtain ⟨j, h, hj⟩ := q5_locate_some l b s hs 0
    rw [Rs.splitGo, h]
    dsimp only
    rw [zero_add]
    have key : (Rs.splitGo (Rs.pAny #['/', '\\']) n ((l ++ s :: b).drop (j + 1))).getLast? = some (String.ofList b) := by
      by_cases c : j = l.length
      · subst c
        have : (l ++ s :: b).drop (l.length + 1) = b := by
          rw [← List.drop_drop, List.drop_left]; rfl
        rw [this, bare n b hb]; rfl
      · rw [List.drop_append_of_le_length (by omega)]
        exact ih _ _ _ hs hb (by simp; omega)
    rw [List.getLast?_cons, key]; rfl

theorem q5_last_part (dir : String) (file : String) (s : Char) (hs : q5_sep s = true) (hf : ∀ c ∈ file.toList, q5_sep c = false) :
    ((Rs.getO (Rs.split (dir ++ String.singleton s ++ file) (Rs.pAny #['/', '\\'])).reverse 0).getD (dir ++ String.singleton s ++ file) = file) ∧
      (Rs.getO (Rs.split file (Rs.pAny #['/', '\\'])).reverse 0).getD file = file := by
  have get : ∀ (l : List String) (x : String), l.getLast? = some x → Rs.getO (l.toArray).reverse 0 = some x := by
    intro l x h
    unfold Rs.getO
    rw [← List.head?_reverse] at h
    simp only [List.reverse_toArray]
    cases e : l.reverse with
    | nil => rw [e] at h; cases h
    | cons a r => rw [e] at h; simpa using h
  constructor
  · unfold Rs.split
    rw [get _ file]
    · rfl
    · have : (dir ++ String.singleton s ++ file).toList = dir.toList ++ s :: file.toList := by simp
      rw [this]
      rw [q5_last _ _ _ _ hs hf (by rw [← String.length_toList, this]; simp)]
      simp
  · unfold Rs.split
    rw [get _ file]
    · rfl
    · have : Rs.splitGo (Rs.pAny #['/', '\\']) file.length file.toList = [String.ofList file.toList] := by
        cases file.length with
        | zero => rfl
        | succ n => rw [Rs.splitGo, q5_locate_none _ hf]
      rw [this]; simp

/-- **The kind of a file is that of its name, whatever its folder**: with a folder before it, `/` or `\` between them, a file keeps the
extension its name has alone, for the grids (`.gtx`), for the grids of models and for the triangulations. The name of the file has no
separator in it. -/
theorem q5_extension (dir file suffix : String) (s : Char) (hs : s = '/' ∨ s = '\\') (hf : '/' ∉ file.toList ∧ '\\' ∉ file.toList) :
    gridshift.gtx_name (α := α) (dir ++ String.singleton s ++ file) = gridshift.gtx_name (α := α) file ∧
      models.grid.name_ends (α := α) (dir ++ String.singleton s ++ file) suffix = models.grid.name_ends (α := α) file suffix ∧
      models.tinshift.has_suffix (α := α) (dir ++ String.singleton s ++ file) suffix = models.tinshift.has_suffix (α := α) file suffix := by
  obtain ⟨a, b⟩ := q5_last_part dir file s (by rcases hs with rfl | rfl <;> simp [q5_sep]) (by
    intro c m
    unfold q5_sep
    have h1 : c ≠ '/' := fun e => hf.1 (e ▸ m)
    have h2 : c ≠ '\\' := fun e => hf.2 (e ▸ m)
    simp [h1, h2])
  unfold gridshift.gtx_name models.grid.name_ends models.tinshift.has_suffix
  rw [a, b]
  exact ⟨rfl, rfl, rfl⟩

end ProjModel.Gen.projections.Q5Suffix
