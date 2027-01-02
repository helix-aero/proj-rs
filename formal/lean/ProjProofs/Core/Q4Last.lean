import ProjProofs.Reals
import ProjModel.Gen.api.transformer

/-! # The last operation, for a choice between several -/

namespace ProjModel.Q4Last

open Gen.api.transformer

/-- Among several operations, one is told exactly when one has been used, and it is that one: its name is always there, its accuracy is never negative and is
missing exactly when it is not known (a negative number in the list), and it is a ballpark one exactly when the list says so. -/
theorem q4_last_of_several (t : Transformer ℝ) (a : Gen.iso19111.alternatives.Alternatives ℝ) (h : t.route = .Several a) :
    (t.last_used_operation = none ↔ a.current_item (α := ℝ) = none) ∧ ∀ info, t.last_used_operation = some info →
      ∃ item, a.current_item (α := ℝ) = some item ∧ info.name' (α := ℝ) = some item.name ∧ info.proj_string' (α := ℝ) = item.definition ∧
        info.is_ballpark (α := ℝ) = item.approximate ∧ (∀ x, info.accuracy' (α := ℝ) = some x ↔ x = item.accuracy ∧ 0 ≤ x) ∧
        (info.accuracy' (α := ℝ) = none ↔ item.accuracy < 0) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have e : t.last_used_operation = (a.current_item (α := ℝ)).map fun item =>
      { name := some item.name, accuracy := if (decide (item.accuracy ≥ (0.0 : ℝ))) then some item.accuracy else none, proj_string := item.definition,
        ballpark := item.approximate } := by
    unfold Transformer.last_used_operation
    rw [h]
    dsimp only
    cases hc : a.current_item (α := ℝ) <;> rfl
  rw [e]
  cases hi : a.current_item (α := ℝ) with
  | none => exact ⟨by simp, fun _ q => by cases q⟩
  | some item =>
    refine ⟨by simp, fun info q => ?_⟩
    cases q
    refine ⟨item, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro x
      show (if (decide (item.accuracy ≥ (0.0 : ℝ))) then some item.accuracy else none) = some x ↔ _
      rw [z]
      by_cases p : 0 ≤ item.accuracy
      · simp only [ge_iff_le, p, decide_true, ite_true, Option.some.injEq]
        exact ⟨fun q => ⟨q.symm, q ▸ p⟩, fun q => q.1.symm⟩
      · simp only [ge_iff_le, p, decide_false, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
        rintro ⟨rfl, q⟩; exact p q
    · show (if (decide (item.accuracy ≥ (0.0 : ℝ))) then some item.accuracy else none) = none ↔ _
      rw [z]
      by_cases p : 0 ≤ item.accuracy
      · simp [p]
      · simp [p, not_le.1 p]

end ProjModel.Q4Last
