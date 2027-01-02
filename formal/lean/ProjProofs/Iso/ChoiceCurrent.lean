import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.alternatives.s16
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.bound.s03

/-! # The last used candidate, the points that skip the grids of boxes, and unrelated domains -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives

open LotC

variable {α : Type} [Num α]

/-- The candidate named as last used is one of the list, at the index kept. -/
theorem current_item_mem (self : Alternatives α) (item : Item α) (h : self.current_item = some item) :
    item ∈ self.items ∧ ∃ i, self.current_index = some i ∧ Rs.getO self.items i = some item := by
  unfold Alternatives.current_item at h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨?_, i, hi, h⟩
  exact Array.mem_of_getElem? h

/-- No point, or a geocentric source, never uses the grids of boxes: the whole list is scanned. -/
theorem nearby_none (self : Alternatives α) (point : Option (α × α)) (way : Gen.proj.Direction)
    (h : point = none ∨ ∃ g, self.axes way = .Geocentric g) : self.nearby point way = none := by
  unfold Alternatives.nearby
  rcases h with h | ⟨g, h⟩
  · subst h; rfl
  · cases point with
    | none => rfl
    | some p => simp [h]

/-- A failed point adds at most one line to the log. -/
theorem log_failure_spec (op : Gen.engine.Operation α) (coord : Gen.engine.Coord α) (way : Gen.proj.Direction)
    (log : Array LogLine) : log_failure op coord way log = log ∨ ∃ line, log_failure op coord way log = log.push line := by
  unfold log_failure
  cases Gen.engine.Operation.failure_message op coord way with
  | none => exact Or.inl rfl
  | some text => exact Or.inr ⟨_, rfl⟩

end ProjModel.Gen.iso19111.alternatives

namespace ProjModel.Gen.iso19111.bound

variable {α : Type} [Num α]

/-- One domain at most is never "several unrelated", and more than two always are. -/
theorem several_unrelated_domains_count (crs : Gen.iso19111.model.Crs α) :
    (crs.domains.size ≤ 1 → several_unrelated_domains crs = false) ∧
      (2 < crs.domains.size → several_unrelated_domains crs = true) := by
  unfold several_unrelated_domains
  dsimp only
  have e : ∀ h : crs.domains.size ≠ 2, ¬ (Int.ofNat crs.domains.size = 2) := by
    intro h c; simp at c; exact h (by omega)
  constructor <;> intro h
  · rw [if_neg (e (by omega))]
    exact decide_eq_false (by simp; omega)
  · rw [if_neg (e (by omega))]
    exact decide_eq_true (by simp; omega)

end ProjModel.Gen.iso19111.bound
