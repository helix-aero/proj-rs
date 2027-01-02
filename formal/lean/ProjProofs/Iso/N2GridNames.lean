import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.select.s00

/-! # `iso19111::select`: the grid files named in a PROJ string -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.select

variable {α : Type} [Num α]

/-- A file named by a word `grids=a,b` or `file=a,b` of the text, with or without `+`. -/
def InText (text n : String) : Prop :=
  n.isEmpty = false ∧ ∃ w ∈ Rs.words text, ∃ k v, Rs.splitOnce (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pChar '=') = some (k, v) ∧
    (k = "grids" ∨ k = "file") ∧ n ∈ Rs.split v (Rs.pChar ',')

private theorem collect (l : List String) (P : String → Prop) (f : String → Array String → Array String) (a : Array String)
    (ha : ∀ n ∈ a, P n) (hf : ∀ w ∈ l, ∀ a, (∀ n ∈ a, P n) → ∀ n ∈ f w a, P n) :
    ∀ n ∈ (show Array String from forIn (m := Id) l a fun w s => .yield (f w s)), P n := by
  induction l generalizing a with
  | nil => exact ha
  | cons w l ih =>
    rw [List.forIn_cons]
    exact ih (f w a) (hf w List.mem_cons_self a ha) fun w h => hf w (List.mem_cons_of_mem _ h)

/-- **The files of a PROJ string**: every name answered is not empty and stands in the list of a `grids` or `file` parameter of the text. -/
theorem n2_proj_based_grid_names (text : String) : ∀ n ∈ proj_based_grid_names (α := α) text, InText text n := by
  let f : String → Array String → Array String := fun w a =>
    match Rs.splitOnce (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pChar '=') with
    | some (k, v) => if k = "grids" ∨ k = "file" then
        a ++ ((Rs.split v (Rs.pChar ',')).filter (fun (name : String) => !name.isEmpty)).map (fun (x : String) => x) else a
    | none => a
  have e : proj_based_grid_names (α := α) text = (show Array String from forIn (m := Id) (Rs.words text).toList #[] fun w s => .yield (f w s)) := by
    unfold proj_based_grid_names
    rw [Array.forIn_toList]
    dsimp only [Id.run, pure, bind]
    congr 1
    funext w s
    simp only [f]
    cases Rs.splitOnce (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pChar '=') with
    | none => rfl
    | some p =>
      dsimp only
      split <;> rfl
  rw [e]
  refine collect _ (InText text) f #[] (fun n h => absurd h (Array.not_mem_empty n)) fun w hw a ha n hn => ?_
  simp only [f] at hn
  split at hn
  · rename_i k v q
    split at hn
    · rename_i g
      rcases Array.mem_append.mp hn with h | h
      · exact ha n h
      · obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp h
        obtain ⟨h1, h2⟩ := Array.mem_filter.mp hx
        exact ⟨by simpa using h2, w, Array.mem_toList_iff.mp hw, k, v, q, g, h1⟩
    · exact ha n hn
  · exact ha n hn

end ProjModel.Gen.iso19111.select
