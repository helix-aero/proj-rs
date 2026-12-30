import ProjProofs.Reals
import ProjModel.Gen.iso19111.geodetic_ops.s02

/-! # When a swap of the two axes joins two geographic systems -/

namespace ProjModel.AxisReversal

open ProjModel Gen.iso19111.model Gen.iso19111.geodetic_ops

variable {α : Type} [Num α]

/-- The directions of the axes of a geographic system. -/
def directions (g : GeographicCRS α) : Array String := g.coordinate_system.axes.map Axis.direction

theorem two (d : Array String) (h : d.size = 2) : d = #[Rs.idx d 0, Rs.idx d 1] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [a, b], _ => rfl

theorem three (d : Array String) (h : d.size = 3) : d = #[Rs.idx d 0, Rs.idx d 1, Rs.idx d 2] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [a, b, c], _ => rfl

theorem latitude_first_cases (g : GeographicCRS α) (b : Bool) (h : latitude_first g = some b) :
    (b = true ∧ (directions g = #["north", "east"] ∨ directions g = #["north", "east", "up"])) ∨
      (b = false ∧ (directions g = #["east", "north"] ∨ directions g = #["east", "north", "up"])) := by
  change (if (((directions g).size = 2 ∧ Rs.idx (directions g) 0 = "north" ∧ Rs.idx (directions g) 1 = "east") ∨
      ((directions g).size = 3 ∧ Rs.idx (directions g) 0 = "north" ∧ Rs.idx (directions g) 1 = "east" ∧
        Rs.idx (directions g) 2 = "up")) then some true else
    if (((directions g).size = 2 ∧ Rs.idx (directions g) 0 = "east" ∧ Rs.idx (directions g) 1 = "north") ∨
      ((directions g).size = 3 ∧ Rs.idx (directions g) 0 = "east" ∧ Rs.idx (directions g) 1 = "north" ∧
        Rs.idx (directions g) 2 = "up")) then some false else none) = some b at h
  generalize directions g = d at h ⊢
  split at h
  · rename_i k
    cases h
    refine .inl ⟨rfl, ?_⟩
    rcases k with ⟨n, a, c⟩ | ⟨n, a, c, e⟩
    · left; rw [two d n, a, c]
    · right; rw [three d n, a, c, e]
  · split at h
    · rename_i k
      cases h
      refine .inr ⟨rfl, ?_⟩
      rcases k with ⟨n, a, c⟩ | ⟨n, a, c, e⟩
      · left; rw [two d n, a, c]
      · right; rw [three d n, a, c, e]
    · cases h

/-- Two systems are joined by a plain swap only when one counts north then east and the other east then north, a height
upwards apart: an axis that points west or south never is. -/
theorem reversal_only_north_east (l r : GeographicCRS α) (h : axis_reversal_between l r = true) :
    ((directions l = #["north", "east"] ∨ directions l = #["north", "east", "up"]) ∧
        (directions r = #["east", "north"] ∨ directions r = #["east", "north", "up"])) ∨
      ((directions l = #["east", "north"] ∨ directions l = #["east", "north", "up"]) ∧
        (directions r = #["north", "east"] ∨ directions r = #["north", "east", "up"])) := by
  unfold axis_reversal_between at h
  rw [Bool.and_eq_true] at h
  have k := h.2
  cases hl : latitude_first l with
  | none => rw [hl] at k; cases k
  | some a =>
    cases hr : latitude_first r with
    | none => rw [hl, hr] at k; cases a <;> cases k
    | some b =>
      rw [hl, hr] at k
      have x := latitude_first_cases l a hl
      have y := latitude_first_cases r b hr
      cases a <;> cases b <;> simp at k x y
      · exact .inr ⟨x, y⟩
      · exact .inl ⟨x, y⟩

end ProjModel.AxisReversal
