import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.projstring.s00

/-! # Reading the words of a pipeline: `buildop` and `projstring` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Words
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.buildop LotC

variable {α : Type} [Num α]

/-- `pipeline_requires_input_time`: the time of each point is asked only when a step of the text is a Helmert or a deformation with a
`+t_epoch=`, or a deformation model. -/
theorem n3_requires_input_time (text : String) (h : pipeline_requires_input_time (α := α) text = true) :
    ∃ step ∈ Rs.split text (Rs.pStr " +step "), (Rs.words step).contains "+proj=defmodel" = true ∨
      ((Rs.words step).contains "+proj=helmert" = true ∨ (Rs.words step).contains "+proj=deformation" = true) ∧
        ∃ w ∈ Rs.words step, Rs.startsWith w (Rs.pStr "+t_epoch=") = true := by
  revert h
  unfold pipeline_requires_input_time
  simp only [id_run, id_pure, id_bind]
  generalize hf : (forIn (Rs.split text (Rs.pStr " +step ")) _ _ : Id (Option Bool × Unit)) = s
  suffices k : (fun (s : Option Bool × Unit) => s.1 = some true → ∃ step ∈ Rs.split text (Rs.pStr " +step "),
      (Rs.words step).contains "+proj=defmodel" = true ∨
      ((Rs.words step).contains "+proj=helmert" = true ∨ (Rs.words step).contains "+proj=deformation" = true) ∧
        ∃ w ∈ Rs.words step, Rs.startsWith w (Rs.pStr "+t_epoch=") = true) s by
    intro h
    exact k (by cases e : s.1 with
      | none => rw [e] at h; cases h
      | some b => rw [e] at h; exact congrArg some h)
  rw [← hf]
  refine array_inv _ _ _ (fun _ (s : Option Bool × Unit) => s.1 = none)
    (fun (s : Option Bool × Unit) => s.1 = some true → ∃ step ∈ Rs.split text (Rs.pStr " +step "),
      (Rs.words step).contains "+proj=defmodel" = true ∨
      ((Rs.words step).contains "+proj=helmert" = true ∨ (Rs.words step).contains "+proj=deformation" = true) ∧
        ∃ w ∈ Rs.words step, Rs.startsWith w (Rs.pStr "+t_epoch=") = true) rfl (fun (s : Option Bool × Unit) h k => by rw [h] at k; cases k) ?_
  intro i hi s hs
  have hm := Array.getElem_mem hi
  generalize (Rs.split text (Rs.pStr " +step "))[i] = st at hm ⊢
  split
  · split
    · exact .inl ⟨_, rfl, fun k => by cases k⟩
    · exact .inr ⟨_, rfl, rfl⟩
  · split
    · rename_i c
      split
      · rename_i d
        refine .inl ⟨_, rfl, fun _ => ⟨st, hm, .inr ⟨c, ?_⟩⟩⟩
        obtain ⟨w, hw, e⟩ := Array.any_eq_true'.mp d
        exact ⟨w, hw, e⟩
      · exact .inr ⟨_, rfl, rfl⟩
    · split
      · rename_i d
        exact .inl ⟨_, rfl, fun _ => ⟨st, hm, .inl d⟩⟩
      · exact .inr ⟨_, rfl, rfl⟩

/-- A word without its leading `+`. -/
def trim (w : String) : String := Rs.trimStartMatches w (Rs.pChar '+')

def nestTurn (w : String) (s : Int × Bool) : Except FactoryError (ForInStep (Int × Bool)) :=
  if trim w = "proj=pipeline" ∧ 0 < s.1 ∧ (s.2 = true ∨ trim w = "step") then
    .error (.Unsupported "PROJBasedOperation::create() failed: nested pipeline")
  else .ok (.yield (if trim w = "proj=pipeline" then s.1 + 1 else s.1, if trim w = "step" then true else s.2))

theorem nest_loop (l : List String) : ∀ (n : Int) (s : Bool), 0 ≤ n →
    ((∃ r, forIn l (n, s) nestTurn = .ok r) ↔ ∀ a t b, l = a ++ t :: b → trim t = "proj=pipeline" →
      ¬ ((0 < n ∨ ∃ u ∈ a, trim u = "proj=pipeline") ∧ (s = true ∨ ∃ u ∈ a, trim u = "step"))) := by
  induction l with
  | nil => intro n s h; exact ⟨fun _ a t b e => by simp at e, fun _ => ⟨_, rfl⟩⟩
  | cons w l ih =>
    intro n s h
    rw [List.forIn_cons]
    by_cases c : trim w = "proj=pipeline" ∧ 0 < n ∧ (s = true ∨ trim w = "step")
    · have k : nestTurn w (n, s) = .error (.Unsupported "PROJBasedOperation::create() failed: nested pipeline") := by unfold nestTurn; rw [ite_eq_left c]
      rw [k]
      have hs : s = true := by
        rcases c.2.2 with h | h
        · exact h
        · rw [c.1] at h; exact absurd h (by decide)
      refine ⟨fun ⟨r, h⟩ => (by cases h), fun h => absurd ⟨.inl c.2.1, .inl hs⟩ (h [] w l rfl c.1)⟩
    · have k : nestTurn w (n, s) = .ok (.yield (if trim w = "proj=pipeline" then n + 1 else n, if trim w = "step" then true else s)) := by
        unfold nestTurn; rw [ite_eq_right c]
      rw [k]
      refine (ih _ _ (by split <;> omega)).trans ⟨fun h a t b e q => ?_, fun h a t b e q => ?_⟩
      · cases a with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rintro ⟨x | ⟨u, hu, -⟩, y | ⟨u, hu, -⟩⟩
          · exact c ⟨q, x, .inl y⟩
          all_goals simp at hu
        | cons v a =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have := h a t b rfl q
          rintro ⟨x, y⟩
          refine this ⟨?_, ?_⟩
          · rcases x with x | ⟨u, hu, e⟩
            · left; split <;> omega
            · rcases List.mem_cons.mp hu with rfl | hu
              · left; rw [ite_eq_left e]; omega
              · exact .inr ⟨u, hu, e⟩
          · rcases y with y | ⟨u, hu, e⟩
            · left; simp [y]
            · rcases List.mem_cons.mp hu with rfl | hu
              · left; rw [ite_eq_left e]
              · exact .inr ⟨u, hu, e⟩
      · subst e
        have := h (w :: a) t b rfl q
        rintro ⟨x, y⟩
        refine this ⟨?_, ?_⟩
        · rcases x with x | ⟨u, hu, e⟩
          · split at x
            · rename_i z; exact .inr ⟨w, by simp, z⟩
            · exact .inl x
          · exact .inr ⟨u, by simp [hu], e⟩
        · rcases y with y | ⟨u, hu, e⟩
          · split at y
            · rename_i z; exact .inr ⟨w, by simp, z⟩
            · exact .inl y
          · exact .inr ⟨u, by simp [hu], e⟩

/-- **`reject_nested_pipeline`**: a text is accepted exactly when no word `proj=pipeline` comes after both another one and a word `step`
(a leading `+` does not count). -/
theorem n3_reject_nested (s : String) : reject_nested_pipeline (α := α) s = .ok () ↔
    ∀ a t b, (Rs.words s).toList = a ++ t :: b → trim t = "proj=pipeline" →
      ¬ ((∃ u ∈ a, trim u = "proj=pipeline") ∧ ∃ u ∈ a, trim u = "step") := by
  have k := nest_loop (Rs.words s).toList 0 false (le_refl 0)
  simp only [lt_self_iff_false, false_or, Bool.false_eq_true] at k
  rw [← k]
  unfold reject_nested_pipeline
  dsimp only
  have b : ∀ (F : String → Int × Bool → Except FactoryError (ForInStep (Int × Bool))), (∀ w s, F w s = nestTurn w s) →
      (forIn (Rs.words s) ((0 : Int), false) F : Except FactoryError _) = forIn (Rs.words s).toList ((0 : Int), false) nestTurn := by
    intro F h
    rw [show F = nestTurn from funext fun t => funext fun s => h t s, Array.forIn_toList]
  rw [b]
  · cases (forIn (Rs.words s).toList ((0 : Int), false) nestTurn : Except FactoryError _) with
    | error e => exact ⟨fun h => (by cases h), fun ⟨r, h⟩ => (by cases h)⟩
    | ok r => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => rfl⟩
  · rintro w ⟨n, s⟩
    unfold nestTurn trim
    dsimp only
    by_cases x : Rs.trimStartMatches w (Rs.pChar '+') = "step"
    · simp [x]; rfl
    · by_cases y : Rs.trimStartMatches w (Rs.pChar '+') = "proj=pipeline"
      · by_cases z : 0 < n <;> cases s <;> simp [x, y, z] <;> rfl
      · simp [x, y]; rfl

/-- The words `parse_pipeline` reads: split with the quotes of PROJ, without their `+`. -/
def readWords (α : Type) [Num α] (s : String) : Array String :=
  ((Gen.proj_words.split (α := α) s).map (Gen.proj_words.unquote (α := α))).map fun w => (Rs.stripPrefix w (Rs.pChar '+')).getD w

/-- `parse_pipeline`: a text is read as a pipeline exactly when one of its words is `proj=pipeline`, and the pipeline has one step for
each word `step`: the other words never add nor remove a step. -/
theorem n3_parse_pipeline (s : String) :
    (projstring.parse_pipeline (α := α) s = none ↔ "proj=pipeline" ∉ readWords α s) ∧
      ∀ p, projstring.parse_pipeline (α := α) s = some p → p.steps.size = (readWords α s).toList.count "step" := by
  unfold projstring.parse_pipeline
  simp only [id_run, id_pure, id_bind]
  change ((if ¬ (readWords α s).contains "proj=pipeline" = true then _ else _) = _ ↔ _) ∧
    ∀ p, (if ¬ (readWords α s).contains "proj=pipeline" = true then _ else _) = _ → _
  by_cases c : (readWords α s).contains "proj=pipeline" = true
  · rw [ite_eq_right (not_not.mpr c)]
    refine ⟨by simpa using c, ?_⟩
    intro p h
    cases h
    dsimp only
    refine array_inv (readWords α s) (#[], false, false) _
      (fun i (r : Array projstring.PipeStep × Bool × Bool) => r.1.size = ((readWords α s).toList.take i).count "step")
      (fun (r : Array projstring.PipeStep × Bool × Bool) => r.1.size = (readWords α s).toList.count "step") rfl
      (fun r h => by rw [h, List.take_of_length_le (by simp)]) ?_
    intro i hi r hr
    have e : ((readWords α s).toList.take (i + 1)).count "step" = r.1.size + if (readWords α s)[i] = "step" then 1 else 0 := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.count_append, hr]
      simp [List.count_singleton]
    rw [e]
    generalize (readWords α s)[i] = w
    right
    by_cases a : w = "step"
    · subst a; exact ⟨_, rfl, by simp⟩
    · simp only [a, ite_false, add_zero]
      repeat' split
      all_goals exact ⟨_, rfl, by simp [Rs.setIdx]⟩
  · rw [ite_eq_left c]
    exact ⟨by simpa using c, fun p h => by cases h⟩

end ProjModel.N3Words
