import ProjProofs.LemmasC
import ProjProofs.Core.M6CrsSteps
import ProjModel.Gen.crs.s01
import ProjModel.Gen.crs.s07
import ProjModel.Gen.crs.s06

/-! # `crs`: the texts it writes and cuts

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6CrsText

open Gen.crs LotC

variable {α : Type} [Num α]

/-- The word of a number: none for a zero. -/
def num (k : String) (v : α) : Array String := if ¬ Num.eq v 0.0 then #["+" ++ k ++ "=" ++ format_f64 (α := α) v] else #[]

/-- Without a call of a dictionary (`init=file:code`) in it, a definition is not looked at; with one, it is changed or refused. -/
theorem n6_expand_dictionary_init (d : String) :
    expand_dictionary_init (α := α) d = .ok none ↔ ∀ w ∈ Rs.words d, dictionary_spec (α := α) w = none := by
  unfold expand_dictionary_init
  constructor
  · intro h
    dsimp only at h
    split at h
    · next c =>
      intro w hw
      by_contra k
      exact c (Array.any_eq_true'.2 ⟨w, hw, by cases e : dictionary_spec (α := α) w with
        | none => exact absurd e k
        | some x => rfl⟩)
    · exfalso
      obtain ⟨r, _, h⟩ := bind_eq_ok h
      cases h
  · intro h
    dsimp only
    rw [if_pos (by
      intro c
      obtain ⟨w, hw, k⟩ := Array.any_eq_true'.1 c
      rw [h w hw] at k; cases k)]
    rfl

/-- Cutting a list of words at each `step`: one group more than there are such words, and the groups one after the other
are the other words, in their order. -/
theorem n6_split_steps (w : Array String) :
    (split_steps (α := α) w).size = (w.filter fun x => decide (bare (α := α) x = "step")).size + 1 ∧
      (split_steps (α := α) w).toList.flatMap Array.toList = (w.filter fun x => decide (bare (α := α) x ≠ "step")).toList := by
  unfold split_steps
  simp only [id_run, id_pure, id_bind]
  generalize hr : (forIn w ((#[], #[]) : Array (Array String) × Array String) _ : Id (Array (Array String) × Array String)) = r
  have key : r.1.size = (w.toList.filter fun x => decide (bare (α := α) x = "step")).length ∧
      r.1.toList.flatMap Array.toList ++ r.2.toList = w.toList.filter fun x => decide (bare (α := α) x ≠ "step") := by
    rw [← hr]
    refine array_inv w _ _ (fun n (s : Array (Array String) × Array String) =>
        s.1.size = ((w.toList.take n).filter fun x => decide (bare (α := α) x = "step")).length ∧
          s.1.toList.flatMap Array.toList ++ s.2.toList = (w.toList.take n).filter fun x => decide (bare (α := α) x ≠ "step"))
      (fun (s : Array (Array String) × Array String) => s.1.size = (w.toList.filter fun x => decide (bare (α := α) x = "step")).length ∧
          s.1.toList.flatMap Array.toList ++ s.2.toList = w.toList.filter fun x => decide (bare (α := α) x ≠ "step")) ?_ ?_ ?_
    · simp
    · intro s hs
      have e : w.toList.take w.size = w.toList := List.take_of_length_le (by simp)
      rw [e] at hs; exact hs
    · rintro i hi s ⟨h1, h2⟩
      have e : w.toList.take (i + 1) = w.toList.take i ++ [w[i]] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
      right
      by_cases c : bare (α := α) w[i] = "step"
      · rw [if_pos c]
        refine ⟨_, rfl, ?_, ?_⟩
        · rw [e, List.filter_append]; simp [c, h1]
        · rw [e, List.filter_append, ← h2]; simp [c]
      · rw [if_neg c]
        refine ⟨_, rfl, ?_, ?_⟩
        · rw [e, List.filter_append]; simp [c, h1]
        · rw [e, List.filter_append, ← h2]; simp [c]
  clear hr
  refine ⟨?_, ?_⟩
  · rw [Array.size_push, key.1]; simp [← Array.length_toList]
  · rw [Array.toList_push, List.flatMap_append, Array.toList_filter, ← key.2]; simp

/-- The pipeline of a derived projected CRS: its base is written, without `+no_defs` and `+type=crs`, then its own
conversion; the unit is the one of its first axis. -/
theorem n6_derived_projected_pipeline (d : Gen.iso19111.model.DerivedProjectedCRS α) (s : String) (u : α)
    (h : derived_projected_pipeline d = .ok (s, u)) :
    ∃ base own ax head, Gen.iso19111.model.Crs.export_to_proj_string (α := α) (.Projected d.base_crs) = .ok base ∧
      d.deriving_conversion.export_to_proj_string = .ok own ∧ Rs.getO d.coordinate_system'.axes 0 = some ax ∧
      u = ax.unit'.conversion_to_si ∧ s = "+proj=pipeline " ++ head ++ " +step " ++
        Rs.join ((Rs.words base).filter fun t => !(match t with | "+no_defs" | "+type=crs" => true | _ => false)) " " ++ " +step " ++ own := by
  have ex : ∀ {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β}, Except.mapError f x = .ok a → x = .ok a := by
    intro ε ε' β f x a h
    cases x with
    | ok b => cases h; rfl
    | error e => cases h
  unfold derived_projected_pipeline at h
  obtain ⟨base, h1, h⟩ := bind_eq_ok h
  obtain ⟨own, h2, h⟩ := bind_eq_ok h
  obtain ⟨ax, h3, h⟩ := bind_eq_ok h
  cases h
  refine ⟨base, own, ax, _, ex h1, ex h2, ?_, rfl, rfl⟩
  revert h3
  cases Rs.getO d.coordinate_system'.axes 0 with
  | none => intro e; cases e
  | some a => intro e; cases e; rfl

end ProjModel.N6CrsText
