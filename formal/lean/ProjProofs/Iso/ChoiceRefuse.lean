import ProjProofs.Iso.Alternatives
import ProjModel.Gen.iso19111.alternatives.s16

/-! # `iso19111::alternatives`: a point no candidate serves is refused -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives

open LotC

/-- When `suggest` finds no candidate for the point and the list has none that needs no grid, `transform` refuses the point
with `NoOperation`: no other candidate is tried. -/
theorem transform_refuses (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (log : Array LogLine)
    (none_covers : self.suggest (self.box_point coord way) #[none, none]
      (if self.policy = .Warn ∧ ¬ self.warn = true then .InstantiableOnly else .Any) way = none)
    (no_free : ∀ item ∈ self.items, item.grid_free = false) :
    self.transform coord way log = .error .NoOperation := by
  have nf : (self.items.mapIdx fun k x => ((k : ℤ), x)).find? (fun x => match x with | (_, item) => item.grid_free) = none := by
    rw [Array.find?_eq_none]
    intro p hp
    obtain ⟨k, hk, e⟩ := Array.mem_iff_getElem.mp hp
    rw [Array.getElem_mapIdx] at e
    subst e
    simp [no_free _ (Array.getElem_mem _)]
  have from_none : (self.transform_from coord way log).1.1 = .error .NoOperation := by
    unfold Alternatives.transform_from
    dsimp only
    have r3 : Rs.rangeI 0 (2 + 1) = #[0, 1, 2] := by
      rw [rangeI_cons 0 (2 + 1) (by norm_num), rangeI_cons (0 + 1) (2 + 1) (by norm_num),
        rangeI_cons (0 + 1 + 1) (2 + 1) (by norm_num), rangeI_nil (0 + 1 + 1 + 1) (2 + 1) (by norm_num)]
      rfl
    rw [r3, ← Array.forIn_toList]
    simp only [List.forIn_cons, none_covers, pure_bind]
    rw [nf]
    rfl
  unfold Alternatives.transform
  dsimp only
  rw [from_none]
  rfl

end ProjModel.Gen.iso19111.alternatives
