import ProjProofs.LemmasC
import ProjProofs.Core.TxCreate

/-! # The steps of a pipeline are those of its text -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Pipeline

open LotC Gen.engine TxCreate

variable {α : Type} [Num α]

private theorem r5_set_get {β : Type} (a : Array β) (i : Int) (v : β) (j : Nat) (h1 : j < (Rs.setIdx a i v).size) (h2 : j < a.size) :
    (Rs.setIdx a i v)[j] = if i.toNat = j then v else a[j] := by
  apply Option.some.inj
  rw [← Array.getElem?_eq_getElem h1]
  unfold Rs.setIdx
  rw [Array.getElem?_setIfInBounds]
  by_cases k : i.toNat = j
  · subst k; simp [h2]
  · simp [k, h2]

private theorem r5_turned (steps out : Array (PipeStep α)) (h : (forIn (Rs.rangeI 0 (Int.ofNat steps.size)) steps fun i steps =>
    (pure (ForInStep.yield (Rs.setIdx steps i ({ Rs.idx steps i with inverted := !(Rs.idx steps i).inverted } : PipeStep α))) : Except CreateError _)) = .ok out) :
    out.toList.map (·.inverted) = steps.toList.map (fun s => !s.inverted) := by
  have key : out.size = steps.size ∧ ∀ j (h1 : j < out.size) (h2 : j < steps.size), out[j].inverted = !steps[j].inverted := by
    refine range_inv_e 0 (Int.ofNat steps.size) (by simp) steps out _
      (fun n s => s.size = steps.size ∧ ∀ j (h1 : j < s.size) (h2 : j < steps.size), s[j].inverted = if (j : Int) < n then !steps[j].inverted else steps[j].inverted)
      (fun s => s.size = steps.size ∧ ∀ j (h1 : j < s.size) (h2 : j < steps.size), s[j].inverted = !steps[j].inverted) ?_ ?_ ?_ h
    · exact ⟨rfl, fun j _ _ => by rw [ite_eq_right (by omega)]⟩
    · rintro s ⟨a, b⟩
      exact ⟨a, fun j h1 h2 => by rw [b j h1 h2, ite_eq_left (by simpa using h2)]⟩
    · rintro i s t h0 h1 ⟨a, b⟩ ht
      cases ht
      refine ⟨by simpa using a, fun j j1 j2 => ?_⟩
      have h1' : i < steps.size := by simpa using h1
      have js : j < s.size := by omega
      have e : (Rs.setIdx s i ({ Rs.idx s i with inverted := !(Rs.idx s i).inverted } : PipeStep α))[j] =
          if i.toNat = j then ({ Rs.idx s i with inverted := !(Rs.idx s i).inverted } : PipeStep α) else s[j] := r5_set_get s i _ j j1 js
      rw [e]
      by_cases k : i.toNat = j
      · subst k
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        show (!(Rs.idx s i).inverted) = _
        rw [idx_eq s i js, b _ js j2, ite_eq_right (by omega)]
      · rw [ite_eq_right k, b j js j2]
        by_cases q : (j : Int) < i
        · rw [ite_eq_left q, ite_eq_left (by omega)]
        · rw [ite_eq_right q, ite_eq_right (by omega)]
  apply List.ext_getElem
  · simpa using key.1
  · intro j h1 h2
    simp only [List.length_map, Array.length_toList] at h1 h2
    simp only [List.getElem_map, Array.getElem_toList]
    exact key.2 j h1 h2

/-- The steps of an accepted pipeline are the parts of its text after the first, one for one and in order, each turned exactly when its part has the word `inv`; with `inv` in the
first part, they are taken in the reverse order and every direction is turned. No step is lost, none is added. -/
theorem r5_pipeline_steps (definition : String) (force : Gen.proj.ForceOver) (unknown : UnknownKeys) (p : Pipeline α)
    (h : build_pipeline (α := α) definition force unknown = .ok p) :
    let parts := (split_pipeline (α := α) definition).toList
    let turned := parts.tail.map (has_inv (α := α))
    p.steps.toList.map (·.inverted) = if has_inv (α := α) (parts.headD default) = true then turned.reverse.map (!·) else turned := by
  intro parts turned
  unfold build_pipeline build_pipeline.once at h
  have head : Rs.idx (split_pipeline (α := α) definition) 0 = parts.headD default := by
    simp only [parts]
    unfold Rs.idx
    generalize split_pipeline (α := α) definition = a
    obtain ⟨l⟩ := a
    cases l <;> simp [Array.getD]
  have tail : (Rs.slice (split_pipeline (α := α) definition) 1 (Int.ofNat (split_pipeline (α := α) definition).size)).toList = parts.tail := by
    simp only [parts]
    unfold Rs.slice
    generalize split_pipeline (α := α) definition = a
    obtain ⟨l⟩ := a
    simp [List.drop_one, List.take_of_length_le]
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨header, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  rcases ha : Params.append (α := α) header "over" true with ⟨i, header'⟩
  rw [ha] at h
  rcases pick h with h | h
  all_goals
    obtain ⟨steps, h1, h⟩ := bind_ok h
    have made : steps.toList.map (·.inverted) = turned := by
      have := array_inv_e _ _ steps _ (fun n s => s.toList.map (·.inverted) = ((Rs.slice (split_pipeline (α := α) definition) 1
          (Int.ofNat (split_pipeline (α := α) definition).size)).toList.take n).map (has_inv (α := α)))
        (fun s => s.toList.map (·.inverted) = (Rs.slice (split_pipeline (α := α) definition) 1 (Int.ofNat (split_pipeline (α := α) definition).size)).toList.map (has_inv (α := α)))
        (by simp) (fun s hs => by rw [hs, List.take_of_length_le (by simp)]) ?_ h1
      · rw [this, tail]
      · intro n hn s t hs hr
        obtain ⟨_, -, hr⟩ := bind_ok hr
        obtain ⟨_, -, hr⟩ := bind_ok hr
        obtain ⟨_, -, hr⟩ := bind_ok hr
        obtain ⟨_, -, hr⟩ := bind_ok hr
        obtain ⟨_, -, hr⟩ := bind_ok hr
        obtain ⟨-, hr⟩ := refused hr
        obtain ⟨-, hr⟩ := refused hr
        obtain ⟨_, -, hr⟩ := bind_ok hr
        obtain ⟨_, -, hr⟩ := bind_ok hr
        cases hr
        dsimp only
        rw [Array.toList_push, List.map_append, hs, List.take_add_one, List.map_append, List.getElem?_eq_getElem (by simpa using hn)]
        simp
    by_cases hb : has_inv (α := α) (Rs.idx (split_pipeline (α := α) definition) 0) = true
    · rw [ite_eq_left hb] at h
      obtain ⟨s, h2, h⟩ := bind_ok h
      have t := r5_turned _ _ h2
      have e : p.steps = s := by
        obtain ⟨-, h⟩ := refused h
        obtain ⟨_, -, h⟩ := bind_ok h
        obtain ⟨_, -, h⟩ := bind_ok h
        cases h
        rfl
      rw [e, t, ← head, ite_eq_left hb, ← made]
      simp [Function.comp_def, List.map_reverse]
    · rw [ite_eq_right hb] at h
      have e : p.steps = steps := by
        obtain ⟨-, h⟩ := refused h
        obtain ⟨_, -, h⟩ := bind_ok h
        obtain ⟨_, -, h⟩ := bind_ok h
        cases h
        rfl
      rw [e, ← head, ite_eq_right hb, made]

end ProjModel.R5Pipeline
