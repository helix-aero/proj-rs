import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s03

/-! # `CompoundCRS::create`: which CRSs may be joined (ISO 19111, 9.4) -/

namespace ProjModel.Q7Compound

open ProjModel ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- Two CRSs are joined exactly when the first is horizontal with two axes and the second a height (a vertical CRS, or an engineering CRS of
one axis), or an engineering CRS of at most two axes and a vertical CRS, or a spatial CRS and a temporal or parametric one. -/
theorem q7_may_be_joined (a b : Crs α) : may_be_joined a b = true ↔
    ((part_kind a).1 = .Horizontal ∧ (part_kind a).2 = 2 ∧
      ((part_kind b).1 = .Vertical ∨ ((part_kind b).1 = .Engineering ∧ (part_kind b).2 = 1))) ∨
    ((part_kind a).1 = .Engineering ∧ (part_kind a).2 ≤ 2 ∧ (part_kind b).1 = .Vertical) ∨
    (((part_kind a).1 = .Horizontal ∨ (part_kind a).1 = .Geodetic ∨ (part_kind a).1 = .Engineering ∨ (part_kind a).1 = .Vertical) ∧
      ((part_kind b).1 = .Temporal ∨ (part_kind b).1 = .Parametric)) := by
  unfold may_be_joined
  generalize part_kind a = x
  generalize part_kind b = y
  obtain ⟨k, n⟩ := x
  obtain ⟨l, m⟩ := y
  cases k <;> cases l <;> simp

/-- Two vertical CRSs, two projected ones, or a vertical then a projected one are never joined. -/
theorem q7_never_joined (v w : VerticalCRS α) (p q : ProjectedCRS α) :
    may_be_joined (.Vertical v) (.Vertical w) = false ∧ may_be_joined (.Projected p) (.Projected q) = false ∧
      may_be_joined (.Vertical v) (.Projected p) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Bool.eq_false_iff, Ne, q7_may_be_joined] <;> simp [part_kind]

/-- A compound CRS read from a text is the one `create` makes of its parts, and the first two may be joined. -/
theorem q7_of_text (name : String) (l : Array (Crs α)) (c : CompoundCRS α) (h : CompoundCRS.of_text name l = .ok c) :
    CompoundCRS.create name l = .ok c ∧ ∀ a b rest, l.toList = a :: b :: rest → may_be_joined a b = true := by
  unfold CompoundCRS.of_text at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    next joined =>
    refine ⟨h, fun a b rest e => ?_⟩
    obtain ⟨l⟩ := l
    cases e
    simpa [Rs.idx] using joined
  · next short =>
    refine ⟨h, fun a b rest e => ?_⟩
    obtain ⟨l⟩ := l
    cases e
    simp at short

end ProjModel.Q7Compound
