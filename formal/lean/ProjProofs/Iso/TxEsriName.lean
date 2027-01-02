import ProjProofs.Reals
import ProjProofs.Core.TextWords
import ProjModel.Gen.iso19111.wkt.s00

/-! # The names of ESRI WKT -/

namespace ProjModel.TxEsriName

open ProjModel Gen.iso19111.wkt

variable {α : Type} [Num α]

/-- A character an ESRI name keeps. -/
def Kept (c : Char) : Prop := (c = '+' ∨ c = '-') ∨ Rs.isAlnum (Rs.cp c) = true

instance (c : Char) : Decidable (Kept c) := by unfold Kept; infer_instance

/-- One character of the name, on the text written so far and the mark of a gap. -/
def turn (s : String × Bool) (c : Char) : String × Bool :=
  if Kept c then ((if s.2 = true ∧ ¬ s.1.isEmpty = true then s.1.push '_' else s.1).push c, false) else (s.1, true)

def plain (name : String) : Prop := ∀ s ∈ ["(m)", "(ftUS)", "(E-N)", "(N-E)"], Rs.stripSuffix name (Rs.pStr s) = none

theorem morph_eq (name : String) (h : plain name) :
    morph_name_to_esri (α := α) name = (name.toList.foldl turn ("", false)).1 := by
  unfold morph_name_to_esri
  have h1 := h "(m)" (by simp)
  have h2 := h "(ftUS)" (by simp)
  have h3 := h "(E-N)" (by simp)
  have h4 := h "(N-E)" (by simp)
  have none_left : (#["(m)", "(ftUS)", "(E-N)", "(N-E)"] : Array String).findSome?
      (fun (suffix : String) => Rs.stripSuffix name (Rs.pStr suffix)) = none := by
    simp [h1, h2, h3, h4]
  have stops : ∀ (f : ℕ → String → Id (ForInStep String)), (∀ i, f i name = pure (ForInStep.done name)) →
      (forIn [0:Rs.loopFuel] name f : Id String) = pure name := by
    intro f hf
    obtain ⟨n, hn⟩ : ∃ n, Rs.loopFuel = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by unfold Rs.loopFuel; omega)).symm⟩
    rw [hn, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      List.range'_succ, List.forIn_cons, hf]
    rfl
  have rest : Rs.sliceStr name (Rs.slen name) (Rs.slen name) = "" := by
    have whole : Rs.slen name = (Rs.bytesOf name.toList : Int) := by
      have := TextE2.slen_ofList name.toList
      rwa [String.ofList_toList] at this
    have := TextE2.sliceStr_mid name.toList [] []
    rw [whole]
    simpa [Rs.bytesOf] using this
  dsimp only
  rw [stops _ (fun i => by rw [none_left])]
  simp only [pure_bind, rest]
  have key : ∀ (l : List Char) (s : String × Bool),
      (forIn l s fun ch s => pure (ForInStep.yield (turn s ch)) : Id (String × Bool)) = l.foldl turn s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons c l ih => intro s; rw [List.forIn_cons, pure_bind]; exact ih _
  have step : (fun (ch : Char) (s : String × Bool) => (
      if (ch = '+' ∨ ch = '-') ∨ Rs.isAlnum (Rs.cp ch) = true then
        if s.2 = true ∧ ¬ s.1.isEmpty = true then pure (ForInStep.yield ((s.1.push '_').push ch, false))
        else pure (ForInStep.yield (s.1.push ch, false))
      else pure (ForInStep.yield (s.1, true)) : Id (ForInStep (String × Bool))))
      = fun ch s => pure (ForInStep.yield (turn s ch)) := by
    funext ch s
    unfold turn
    by_cases h : Kept ch
    · rw [ite_eq_left h]
      unfold Kept at h
      rw [ite_eq_left h]
      split <;> rfl
    · rw [ite_eq_right h]
      unfold Kept at h
      rw [ite_eq_right h]
  rw [step, Rs.chars, ← Array.forIn_toList, List.toList_toArray, key]
  exact String.append_empty

/-- What is written so far is a fixed point, and holds only what a name keeps and `_`. -/
def Inv (s : String × Bool) : Prop :=
  s.1.toList.foldl turn ("", false) = (s.1, false) ∧ ∀ c ∈ s.1.toList, Kept c ∨ c = '_'

theorem inv_turn (s : String × Bool) (c : Char) (h : Inv s) : Inv (turn s c) := by
  obtain ⟨o, u⟩ := s
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  unfold turn
  by_cases hc : Kept c
  · rw [ite_eq_left hc]
    dsimp only
    by_cases hu : u = true ∧ ¬ o.isEmpty = true
    · rw [ite_eq_left hu]
      constructor
      · dsimp only
        rw [String.toList_push, String.toList_push, List.foldl_append, List.foldl_append, h1]
        have hn : ¬ Kept '_' := by decide
        have hu2 : ¬ o.isEmpty = true := hu.2
        simp [turn, hn, hc, hu2]
      · intro d hd
        simp only [String.toList_push, List.mem_append, List.mem_singleton] at hd
        rcases hd with (hd | rfl) | rfl
        · exact h2 d hd
        · exact .inr rfl
        · exact .inl hc
    · rw [ite_eq_right hu]
      constructor
      · dsimp only
        rw [String.toList_push, List.foldl_append, h1]
        simp [turn, hc]
      · intro d hd
        simp only [String.toList_push, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact h2 d hd
        · exact .inl hc
  · rw [ite_eq_right hc]
    exact ⟨h1, h2⟩

theorem inv_all (l : List Char) : ∀ s, Inv s → Inv (l.foldl turn s) := by
  induction l with
  | nil => intro s h; exact h
  | cons c l ih => intro s h; exact ih _ (inv_turn s c h)

theorem no_suffix (o : String) (h : ∀ c ∈ o.toList, Kept c ∨ c = '_') : plain o := by
  intro s hs
  have hp : ∃ r, s.toList = '(' :: r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp; rfl⟩
  obtain ⟨r, hr⟩ := hp
  unfold Rs.stripSuffix
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro k _ hk
  unfold Rs.pStr at hk
  by_cases hq : s.toList.isPrefixOf (o.toList.drop k) = true
  · rw [List.isPrefixOf_iff_prefix, hr] at hq
    have : '(' ∈ o.toList := List.mem_of_mem_drop (hq.subset (by simp))
    rcases h _ this with h | h <;> revert h <;> decide
  · rw [ite_eq_right hq] at hk
    simp at hk

/-- A name without the endings `(m)`, `(ftUS)`, `(E-N)`, `(N-E)` becomes a name of ASCII letters, digits, `+`, `-` and
`_` only. -/
theorem tx_esri_name_chars (name : String) (h : plain name) :
    ∀ c ∈ (morph_name_to_esri (α := α) name).toList, Kept c ∨ c = '_' := by
  rw [morph_eq name h]
  exact (inv_all name.toList ("", false) ⟨rfl, by simp⟩).2

/-- Such a name is changed once: the answer is its own ESRI name. -/
theorem tx_esri_name_twice (name : String) (h : plain name) :
    morph_name_to_esri (α := α) (morph_name_to_esri (α := α) name) = morph_name_to_esri (α := α) name := by
  have hi := inv_all name.toList ("", false) ⟨rfl, by simp⟩
  rw [morph_eq name h, morph_eq _ (no_suffix _ hi.2), hi.1]

end ProjModel.TxEsriName
