import ProjProofs.LemmasC
import ProjModel.Gen.proj.s05

/-! # The options of a transformation between two CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Options

open LotC Gen.proj

variable {α : Type} [Num α]

/-- An option that has one of the five names, with a value this name takes. -/
def r5_known (item : String) : Prop :=
  (option_value (α := α) item "FORCE_OVER=").isSome = true ∨ (option_value (α := α) item "ACCURACY=").isSome = true ∨
    (∃ v, option_value (α := α) item "ALLOW_BALLPARK=" = some v ∧ (Rs.eqIgnoreCase v "yes" = true ∨ Rs.eqIgnoreCase v "no" = true)) ∨
    (∃ v, option_value (α := α) item "ONLY_BEST=" = some v) ∨ (option_value (α := α) item "AUTHORITY=").isSome = true

/-- Options that are accepted have, every one of them, one of the five names, and a value yes or no for the operations of low quality: a misspelt name is never passed over. The
longitudes are left unwrapped only when an option asks for it, and the operations of low quality are left out only when an option says no. -/
theorem r5_options (o : Array String) (r : ForceOver × Gen.iso19111.select.FacadeRequest α) (h : crs_to_crs_options (α := α) (some o) = .ok r) :
    (∀ item ∈ o, item ≠ "" → r5_known (α := α) item) ∧
      (r.1 = .Yes ↔ ∃ item ∈ o, item ≠ "" ∧ ∃ v, option_value (α := α) item "FORCE_OVER=" = some v ∧ Rs.eqIgnoreCase v "yes" = true) ∧
      (r.2.filter.ballpark = .Forbidden → ∃ item ∈ o, ∃ v, option_value (α := α) item "ALLOW_BALLPARK=" = some v ∧ Rs.eqIgnoreCase v "no" = true) := by
  have mem : ∀ item, item ∈ ((some o).getD default).filter (fun (item : String) => !item.isEmpty) ↔ item ∈ o ∧ item ≠ "" := by
    intro item
    simp [Array.mem_filter]
  unfold crs_to_crs_options at h
  dsimp only at h
  generalize ((some o).getD default).filter (fun (item : String) => !item.isEmpty) = l at mem h
  obtain ⟨s, hs, hr⟩ := bind_eq_ok h
  let Over : String → Prop := fun item => ∃ v, option_value (α := α) item "FORCE_OVER=" = some v ∧ Rs.eqIgnoreCase v "yes" = true
  let Low : String → Prop := fun item => ∃ v, option_value (α := α) item "ALLOW_BALLPARK=" = some v ∧ Rs.eqIgnoreCase v "no" = true
  have key : (∀ j (hj : j < l.size), r5_known (α := α) l[j]) ∧ (s.1 = .Yes ↔ ∃ j, ∃ hj : j < l.size, Over l[j]) ∧
      (s.2.1.ballpark = .Forbidden → ∃ j, ∃ hj : j < l.size, Low l[j]) := by
    refine array_inv_e _ _ s _
      (fun n s => (∀ j (hj : j < l.size), j < n → r5_known (α := α) l[j]) ∧ (s.1 = .Yes ↔ ∃ j, ∃ hj : j < l.size, j < n ∧ Over l[j]) ∧
        (s.2.1.ballpark = .Forbidden → ∃ j, ∃ hj : j < l.size, j < n ∧ Low l[j]))
      (fun s => (∀ j (hj : j < l.size), r5_known (α := α) l[j]) ∧ (s.1 = .Yes ↔ ∃ j, ∃ hj : j < l.size, Over l[j]) ∧
        (s.2.1.ballpark = .Forbidden → ∃ j, ∃ hj : j < l.size, Low l[j])) ?_ ?_ ?_ hs
    · refine ⟨fun j _ h => absurd h (by omega), ⟨fun h => (by cases h), fun ⟨j, _, h, _⟩ => absurd h (by omega)⟩, fun h => (by cases h)⟩
    · rintro s ⟨h1, h2, h3⟩
      exact ⟨fun j hj => h1 j hj hj, h2.trans ⟨fun ⟨j, hj, _, k⟩ => ⟨j, hj, k⟩, fun ⟨j, hj, k⟩ => ⟨j, hj, hj, k⟩⟩, fun k => (h3 k).imp fun j ⟨hj, _, k⟩ => ⟨hj, k⟩⟩
    · rintro i hi s t ⟨h1, h2, h3⟩ ht
      have know : ∀ (q : r5_known (α := α) l[i]), ∀ j (hj : j < l.size), j < i + 1 → r5_known (α := α) l[j] := by
        intro q j hj k
        rcases Nat.lt_succ_iff_lt_or_eq.1 k with k | rfl
        · exact h1 j hj k
        · exact q
      have over_same : (¬ Over l[i]) → (s.1 = .Yes ↔ ∃ j, ∃ hj : j < l.size, j < i + 1 ∧ Over l[j]) := by
        intro no
        rw [h2]
        constructor
        · rintro ⟨j, hj, k, q⟩; exact ⟨j, hj, by omega, q⟩
        · rintro ⟨j, hj, k, q⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 k with k | rfl
          · exact ⟨j, hj, k, q⟩
          · exact absurd q no
      have low_same : s.2.1.ballpark = .Forbidden → ∃ j, ∃ hj : j < l.size, j < i + 1 ∧ Low l[j] :=
        fun k => (h3 k).imp fun j ⟨hj, k, q⟩ => ⟨hj, by omega, q⟩
      split at ht
      · rename_i v hv
        have q : r5_known (α := α) l[i] := .inl (by rw [hv]; rfl)
        split at ht
        · rename_i y
          cases ht
          exact ⟨know q, ⟨fun _ => ⟨i, hi, by omega, v, hv, y⟩, fun _ => rfl⟩, low_same⟩
        · rename_i y
          cases ht
          refine ⟨know q, over_same ?_, low_same⟩
          rintro ⟨v', e, y'⟩
          rw [hv] at e; cases e; exact y y'
      · rename_i no
        have no : ¬ Over l[i] := by rintro ⟨v, e, _⟩; exact no v e
        split at ht
        · rename_i v hv
          obtain ⟨x, -, hx⟩ := bind_eq_ok ht
          cases hx
          exact ⟨know (.inr (.inl (by rw [hv]; rfl))), over_same no, low_same⟩
        · split at ht
          · rename_i v hv
            split at ht
            · rename_i y
              cases ht
              exact ⟨know (.inr (.inr (.inl ⟨v, hv, .inl y⟩))), over_same no, fun k => by cases k⟩
            · split at ht
              · rename_i y
                cases ht
                exact ⟨know (.inr (.inr (.inl ⟨v, hv, .inr y⟩))), over_same no, fun _ => ⟨i, hi, by omega, v, hv, y⟩⟩
              · cases ht
          · split at ht
            · rename_i v hv
              have q : r5_known (α := α) l[i] := .inr (.inr (.inr (.inl ⟨v, hv⟩)))
              split at ht
              · cases ht; exact ⟨know q, over_same no, low_same⟩
              · split at ht
                · cases ht; exact ⟨know q, over_same no, low_same⟩
                · cases ht
            · split at ht
              · rename_i v hv
                cases ht
                exact ⟨know (.inr (.inr (.inr (.inr (by rw [hv]; rfl))))), over_same no, low_same⟩
              · cases ht
  cases hr
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨fun item hm hne => ?_, k2.trans ⟨?_, ?_⟩, fun k => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ((mem item).2 ⟨hm, hne⟩)
    exact k1 j hj
  · rintro ⟨j, hj, q⟩
    have m := (mem _).1 (Array.getElem_mem hj)
    exact ⟨_, m.1, m.2, q⟩
  · rintro ⟨item, hm, hne, q⟩
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ((mem item).2 ⟨hm, hne⟩)
    exact ⟨j, hj, q⟩
  · obtain ⟨j, hj, q⟩ := k3 k
    exact ⟨_, ((mem _).1 (Array.getElem_mem hj)).1, q⟩

end ProjModel.R5Options
