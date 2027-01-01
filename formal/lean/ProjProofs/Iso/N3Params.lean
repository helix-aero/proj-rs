import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.buildop.s03

/-! # `iso19111::buildop`: comparing the parameters of two operations, refusing a pipeline inside a pipeline -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Params
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.buildop LotC

variable {α : Type} [Num α]

/-- One parameter of the left list looked for in the right one: an equivalent is said to be found only when there is one. -/
theorem scan (p : Parameter α) (r : Array (Parameter α)) (c : equiv.Equivalence) (used : Array Bool) :
    (Id.run (forIn (Array.mapIdx (fun k x => ((k : Int), x)) r) (used, false, false)
      (fun x (s : Array Bool × Bool × Bool) => ((if Rs.idx s.1 x.1 = true then ForInStep.yield (s.1, s.2.1, s.2.2)
        else if parameter_equivalent p x.2 c = true then ForInStep.done (Rs.setIdx s.1 x.1 true, true, s.2.2)
        else if parameter_names_match p x.2 c = true then ForInStep.done (Rs.setIdx s.1 x.1 true, s.2.1, true)
        else ForInStep.yield (s.1, s.2.1, s.2.2)) : Id (ForInStep (Array Bool × Bool × Bool)))))).2.1 = true →
      ∃ q ∈ r, parameter_equivalent p q c = true := by
  refine array_inv _ _ _ (fun _ (s : Array Bool × Bool × Bool) => s.2.1 = false) (fun (s : Array Bool × Bool × Bool) => s.2.1 = true → ∃ q ∈ r, parameter_equivalent p q c = true) rfl
    (fun s h k => by rw [h] at k; cases k) ?_
  intro i hi s hs
  have hr : i < r.size := by simpa using hi
  rw [Array.getElem_mapIdx]
  dsimp only
  split
  · exact .inr ⟨_, rfl, hs⟩
  · split
    · rename_i h
      exact .inl ⟨_, rfl, fun _ => ⟨r[i], by simp, h⟩⟩
    · split
      · exact .inl ⟨_, rfl, fun k => by dsimp only at k; rw [hs] at k; cases k⟩
      · exact .inr ⟨_, rfl, hs⟩

/-- **`one_way_parameters`**: when it says yes, every parameter of the left list has an equivalent in the right one or is neutral (0, or 1
for a scale). -/
theorem n3_one_way_parameters (l r : Array (Parameter α)) (c : equiv.Equivalence) (h : one_way_parameters l r c = true) :
    ∀ p ∈ l, (∃ q ∈ r, parameter_equivalent p q c = true) ∨ neutral_parameter p = true := by
  revert h
  unfold one_way_parameters
  simp only [id_run, id_pure, id_bind]
  generalize hf : (forIn l ((none, _) : Option Bool × Array Bool) _ : Id (Option Bool × Array Bool)) = s
  suffices k : (fun (s : Option Bool × Array Bool) => (match s.1 with | some r => r | none => true) = true →
      ∀ p ∈ l, (∃ q ∈ r, parameter_equivalent p q c = true) ∨ neutral_parameter p = true) s by
    intro h; exact k (by rw [← h]; cases s.1 <;> rfl)
  rw [← hf]
  refine array_inv l _ _ (fun i (s : Option Bool × Array Bool) => s.1 = none ∧
      (∀ j (h : j < l.size), j < i → (∃ q ∈ r, parameter_equivalent l[j] q c = true) ∨ neutral_parameter l[j] = true))
    (fun (s : Option Bool × Array Bool) => (match s.1 with | some r => r | none => true) = true →
      ∀ p ∈ l, (∃ q ∈ r, parameter_equivalent p q c = true) ∨ neutral_parameter p = true) ?_ ?_ ?_
  · exact ⟨rfl, fun j _ h => absurd h (Nat.not_lt_zero j)⟩
  · rintro ⟨x, u⟩ ⟨h1, h2⟩ _ p hp
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hp
    exact h2 j hj hj
  · rintro i hi ⟨x, u⟩ ⟨h1, h2⟩
    dsimp only at h1
    subst h1
    have k := scan l[i] r c u
    dsimp only
    split
    · rename_i e
      have g := k e
      refine .inr ⟨_, rfl, rfl, fun j hj h => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact h2 j hj h
      · exact .inl g
    · split
      · exact .inl ⟨_, rfl, fun h => by cases h⟩
      · rename_i e
        push Not at e
        refine .inr ⟨_, rfl, rfl, fun j hj h => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
        · exact h2 j hj h
        · exact .inr e.2

/-- **`values_equivalent`** outside the strict criterion: when it says yes, every parameter of either list has an equivalent in the other or is
neutral. -/
theorem n3_values_equivalent (l r : Array (Parameter α)) (c : equiv.Equivalence) (hc : c ≠ .Strict) (h : values_equivalent l r c = true) :
    (∀ p ∈ l, (∃ q ∈ r, parameter_equivalent p q c = true) ∨ neutral_parameter p = true) ∧
      ∀ p ∈ r, (∃ q ∈ l, parameter_equivalent p q c = true) ∨ neutral_parameter p = true := by
  unfold values_equivalent at h
  simp only [id_run, id_pure, hc, if_false, Bool.and_eq_true] at h
  exact ⟨n3_one_way_parameters l r c h.1, n3_one_way_parameters r l c h.2⟩

end ProjModel.N3Params
