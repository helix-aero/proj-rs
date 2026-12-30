import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.proj_info.s02
import Mathlib.Tactic

/-! # Small readers: the axes of a PROJJSON system, the name of the operation of a PROJ text -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Small

open ProjModel Gen.iso19111 Gen.iso19111.json

variable {α : Type} [Num α]

private theorem r2_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {r : γ} (h : (x >>= k) = .ok r) :
    ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem r2_strip (w p r : String) (h : Rs.stripPrefix w (Rs.pStr p) = some r) : w = p ++ r := by
  unfold Rs.stripPrefix Rs.pStr at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨n, h1, h2⟩ := h
  split at h1
  · rename_i hp
    cases h1
    have hp := List.isPrefixOf_iff_prefix.1 hp
    obtain ⟨t, ht⟩ := hp
    subst h2
    apply String.toList_inj.1
    rw [String.toList_append, String.toList_ofList, ← ht, ← String.length_toList, List.drop_left]
  · cases h1

private theorem r2_strip_plus (w r : String) (h : Rs.stripPrefix w (Rs.pChar '+') = some r) : w = "+" ++ r := by
  unfold Rs.stripPrefix Rs.pChar at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨n, h1, h2⟩ := h
  generalize hl : w.toList = l at h1 h2
  cases l with
  | nil => cases h1
  | cons c l =>
    unfold Rs.pFn at h1
    dsimp only at h1
    split at h1
    · rename_i hc
      cases h1
      subst h2
      apply String.toList_inj.1
      rw [hl]
      simpa using hc
    · cases h1

/-- The operation of a PROJ text is what follows `proj=` in one of its words, with or without a plus. -/
theorem r2_proj_kind (text k : String) (h : Gen.proj_info.proj_kind (α := α) text = some k) :
    ("proj=" ++ k) ∈ Rs.words text ∨ ("+proj=" ++ k) ∈ Rs.words text := by
  unfold Gen.proj_info.proj_kind at h
  obtain ⟨w, hw, h⟩ := Array.exists_of_findSome?_eq_some h
  dsimp only at h
  replace h : Rs.stripPrefix ((Rs.stripPrefix w (Rs.pChar '+')).getD w) (Rs.pStr "proj=") = some k := by simpa using h
  replace h := r2_strip _ _ _ h
  cases hp : Rs.stripPrefix w (Rs.pChar '+') with
  | none => rw [hp] at h; exact .inl (by rw [← h]; exact hw)
  | some r' =>
    rw [hp] at h
    have hw' := r2_strip_plus _ _ hp
    refine .inr ?_
    have : w = "+proj=" ++ k := by rw [hw', show r' = "proj=" ++ k from h, ← String.append_assoc]; rfl
    rw [← this]; exact hw

/-- The name PROJ prints for a definition is what follows `proj=` in one of its words. -/
theorem r2_proj_name (text k : String) (h : Gen.proj_info.proj_name (α := α) text = some k) : ("proj=" ++ k) ∈ Rs.words text := by
  unfold Gen.proj_info.proj_name at h
  replace h : (Rs.words text).findSome? (fun token => Rs.stripPrefix token (Rs.pStr "proj=")) = some k := by simpa using h
  obtain ⟨w, hw, h⟩ := Array.exists_of_findSome?_eq_some h
  rw [← r2_strip _ _ _ h]; exact hw

/-- A pipeline is written back only when its first word is `proj=pipeline` and it has a step. -/
theorem r2_parameters_of_operation (text r : String) (hp : Gen.proj_info.proj_kind (α := α) text = some "pipeline")
    (h : Gen.proj_info.parameters_of_operation (α := α) text = .ok r) :
    ((Rs.words text).map fun t => (Rs.stripPrefix t (Rs.pChar '+')).getD t)[0]? = some "proj=pipeline" := by
  unfold Gen.proj_info.parameters_of_operation at h
  rw [ite_eq_left hp] at h
  unfold Gen.proj_info.pipeline_definition at h
  dsimp only at h
  by_contra hn
  split at h
  · cases h
  · rename_i hc
    exact hn (by simpa [Rs.getO] using hc)

end ProjModel.R2Small
