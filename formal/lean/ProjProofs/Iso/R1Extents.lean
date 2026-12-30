import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: what two extents have in common -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R1Extents

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem r1from (b : BoundingBox α) : (ObjectDomain.from_bounding_box b).bounding_box = some b := rfl

/-- What two extents with a box have in common is an extent whose box is what the two boxes have in common, and there is nothing exactly when the boxes have
nothing in common. An extent without a box takes nothing away: the first one comes back. -/
theorem r1_intersect_extents (a b : ObjectDomain α) :
    (∀ l r, a.bounding_box = some l → b.bounding_box = some r →
        (intersect_extents a b).bind (·.bounding_box) = l.extent_intersection r ∧ (intersect_extents a b = none ↔ l.extent_intersection r = none))
      ∧ (a.bounding_box = none ∨ b.bounding_box = none → intersect_extents a b = some a) := by
  constructor
  · intro l r hl hr
    unfold intersect_extents
    rw [hl, hr]
    dsimp only
    by_cases c : l.contains r = true
    · have e : l.extent_intersection r = some r := by unfold BoundingBox.extent_intersection; rw [ite_eq_left c]; rfl
      rw [ite_eq_left c, e]
      exact ⟨hr, by constructor <;> intro h <;> cases h⟩
    by_cases d : r.contains l = true
    · have e : l.extent_intersection r = some l := by
        unfold BoundingBox.extent_intersection; rw [ite_eq_right c, ite_eq_left d]; rfl
      rw [ite_eq_right c, ite_eq_left d, e]
      exact ⟨hl, by constructor <;> intro h <;> cases h⟩
    rw [ite_eq_right c, ite_eq_right d]
    cases l.extent_intersection r with
    | none => exact ⟨rfl, by constructor <;> intro _ <;> rfl⟩
    | some e => exact ⟨rfl, by constructor <;> intro h <;> cases h⟩
  · intro h
    unfold intersect_extents
    rcases h with h | h
    · rw [h]
    · rw [h]; cases a.bounding_box <;> rfl

/-- When the operations are sorted for the intersection of the two CRSs and no area of interest is given, the area is what the boxes of the two CRSs have in
common. Without two boxes, or when they have nothing in common, there is no area. -/
theorem r1_sort_extents_intersection (context : CoordinateOperationContext α) (source target : Crs α) (none' : context.area_of_interest = none)
    (use : context.crs_extent_use = .Intersection) :
    let x := sort_extents context source target
    (∀ s t l r, x.source = some s → x.target = some t → s.bounding_box = some l → t.bounding_box = some r →
        x.area.bind (·.bounding_box) = l.extent_intersection r ∧ (x.area = none ↔ l.extent_intersection r = none))
      ∧ (x.source.bind (·.bounding_box) = none ∨ x.target.bind (·.bounding_box) = none → x.area = none) := by
  unfold sort_extents
  generalize crs_extents_of context source target = p
  obtain ⟨a, b⟩ := p
  simp only [SortExtents.new, none', use]
  constructor
  · rintro s t l r rfl rfl hl hr
    dsimp only
    rw [hl, hr]
    dsimp only
    cases l.extent_intersection r with
    | none => simp
    | some e => simp [r1from]
  · intro h
    cases a with
    | none => rfl
    | some a =>
      cases b with
      | none => rfl
      | some b =>
        dsimp only
        rcases h with h | h
        · rw [show a.bounding_box = none from h]
        · rw [show b.bounding_box = none from h]
          cases a.bounding_box <;> rfl

end ProjModel.R1Extents
