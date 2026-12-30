import ProjProofs.LemmasC
import ProjModel.Gen.crs.s07

/-! # What a call of a dictionary, `+init=FILE:SECTION`, is changed into -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Dictionary

open LotC Gen.crs

variable {α : Type} [Num α]

private theorem r5_one_group (words : Array String) (h : ∀ w ∈ words, bare (α := α) w ≠ "step") : split_steps (α := α) words = #[words] := by
  have key : ∀ (l : List String) (g : Array String), (∀ w ∈ l, bare (α := α) w ≠ "step") →
      (forIn l (#[], g) (fun word (s : Array (Array String) × Array String) =>
        if bare (α := α) word = "step" then (pure (ForInStep.yield (s.1.push s.2, #[])) : Id _) else pure (ForInStep.yield (s.1, s.2.push word))) : Id (Array (Array String) × Array String)) =
        (#[], g ++ l.toArray) := by
    intro l
    induction l with
    | nil => intro g _; simp
    | cons w l ih =>
      intro g hl
      rw [List.forIn_cons, ite_eq_right (hl w (by simp))]
      show (forIn l (#[], g.push w) _ : Id _) = _
      rw [ih _ (fun w hw => hl w (by simp [hw]))]
      simp
  unfold split_steps
  have k := key words.toList #[] (fun w hw => h w (by simpa using hw))
  rw [Array.forIn_toList] at k
  dsimp only
  rw [k]
  show (#[] : Array (Array String)).push (#[] ++ words.toList.toArray) = _
  simp

/-- A definition of one step that calls a dictionary becomes the words of the section it names, then its own words less the call, in their order; so its own words come last, and a word it
gives twice is not lost here. For a section that is no pipeline. -/
theorem r5_expand_one_step (definition spec : String) (section' : Array String) (h : ∀ w ∈ Rs.words definition, bare (α := α) w ≠ "step")
    (hs : (Rs.words definition).findSome? (fun word => dictionary_spec (α := α) word) = some spec) (hd : dictionary_section (α := α) spec = .ok section')
    (hp : ∀ w ∈ section', bare (α := α) w ≠ "proj=pipeline") :
    expand_dictionary_init (α := α) definition =
      .ok (some (Rs.join (section' ++ (Rs.words definition).filter (fun word => (dictionary_spec (α := α) word).isNone)) " ")) := by
  have called : (Rs.words definition).any (fun word => (dictionary_spec (α := α) word).isSome) = true := by
    obtain ⟨w, hw, e⟩ := Array.exists_of_findSome?_eq_some hs
    rw [Array.any_eq_true']
    exact ⟨w, hw, by rw [e]; rfl⟩
  have plain : section'.any (fun word => decide (bare (α := α) word = "proj=pipeline")) = false := by
    rw [Array.any_eq_false']
    intro w hw
    simpa using hp w hw
  unfold expand_dictionary_init
  dsimp only
  rw [r5_one_group _ h, ite_eq_right (by rw [called]; decide)]
  have one : (#[Rs.words definition].mapIdx fun k x => ((k : Int), x)) = #[((0 : Int), Rs.words definition)] := by simp
  rw [one, ← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, hs, hd, except_bind_ok, plain, Bool.false_eq_true, ite_false, gt_iff_lt, lt_self_iff_false]
  show Except.ok (some (Rs.join (#[] ++ section' ++ Array.map (fun x => x) _) " ")) = _
  simp

end ProjModel.R5Dictionary
