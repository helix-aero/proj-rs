import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.crs_ops.s01
import ProjModel.Gen.iso19111.geodetic_ops.s02

/-! # `iso19111::crs_ops` and `geodetic_ops`: changes of unit and of axis order -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.crs_ops

open LotC

/-- A parameter is rewritten only when it is a length in another unit; its name and code stay, and the number is either
kept (relabel) or converted. -/
theorem relabel_linear_spec (p q : Gen.iso19111.model.Parameter ℝ) (ch : ParameterLinearUnit ℝ)
    (h : relabel_linear p ch = some q) :
    ∃ m unit, p.value = .Measure m ∧ (ch = .Relabel unit ∨ ch = .Convert unit) ∧ m.unit.kind = .Linear ∧
      same_measure_unit m.unit unit = false ∧ q.name = p.name ∧ q.code = p.code ∧ q.code_space = p.code_space ∧
      q.value = Gen.iso19111.model.ParameterValue.measure
        (match ch with | .Relabel _ => m.value | .Convert u => m.convert_to u) unit := by
  obtain ⟨name, space, code, value⟩ := p
  unfold relabel_linear at h
  cases value with
  | Measure m =>
    cases ch with
    | Relabel u =>
      change (if m.unit.kind ≠ .Linear ∨ same_measure_unit m.unit u = true then none else
        some ⟨name, space, code, Gen.iso19111.model.ParameterValue.measure m.value u⟩) = some q at h
      by_cases c : m.unit.kind ≠ .Linear ∨ same_measure_unit m.unit u = true
      · rw [if_pos c] at h
        cases h
      rw [if_neg c] at h
      push_neg at c
      cases h
      exact ⟨m, u, rfl, Or.inl rfl, c.1, by simpa using c.2, rfl, rfl, rfl, rfl⟩
    | Convert u =>
      change (if m.unit.kind ≠ .Linear ∨ same_measure_unit m.unit u = true then none else
        some ⟨name, space, code, Gen.iso19111.model.ParameterValue.measure (m.convert_to u) u⟩) = some q at h
      by_cases c : m.unit.kind ≠ .Linear ∨ same_measure_unit m.unit u = true
      · rw [if_pos c] at h
        cases h
      rw [if_neg c] at h
      push_neg at c
      cases h
      exact ⟨m, u, rfl, Or.inr rfl, c.1, by simpa using c.2, rfl, rfl, rfl, rfl⟩
  | _ => cases h

/-- Converting keeps the length in metres, for a destination unit that has a factor. -/
theorem convert_keeps_si (m : Gen.iso19111.model.Measure ℝ) (u : Gen.iso19111.model.UnitOfMeasure ℝ) (h : u.factor ≠ 0) :
    m.convert_to u * u.factor = m.si_value := by
  have e : ∀ a b : ℝ, Num.eq a b ↔ a = b := fun _ _ => Iff.rfl
  unfold Gen.iso19111.model.Measure.convert_to
  rw [if_neg (by simpa [e, zero_lit] using h)]
  exact div_mul_cancel₀ _ h

/-- Only a linear axis changes unit; its direction never changes. -/
theorem replace_linear_axis_spec (a : Gen.iso19111.model.Axis ℝ) (u : Gen.iso19111.model.UnitOfMeasure ℝ) :
    (replace_linear_axis a u).direction = a.direction ∧
      (replace_linear_axis a u).unit = if a.unit.kind = .Linear then u else a.unit := by
  unfold replace_linear_axis
  by_cases c : a.unit.kind = .Linear <;> simp [c]

end ProjModel.Gen.iso19111.crs_ops

namespace ProjModel.Gen.iso19111.geodetic_ops

open LotC

/-- The first axis reads as latitude for north or south, as longitude for east or west, else as neither. -/
theorem latitude_first_spec (crs : Gen.iso19111.model.GeographicCRS ℝ) (b : Bool) (h : latitude_first crs = some b) :
    ∃ a, Rs.getO crs.coordinate_system'.axes' 0 = some a ∧
      (if b then a.direction' = "north" ∨ a.direction' = "south" else a.direction' = "east" ∨ a.direction' = "west") := by
  unfold latitude_first at h
  cases e : Rs.getO crs.coordinate_system'.axes' 0 with
  | none =>
    rw [e] at h
    cases h
  | some a =>
    rw [e] at h
    refine ⟨a, rfl, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h <;> cases h <;> simp [*]

/-- A reversal of axes between two geographic CRSs is reported only when one writes latitude first and the other
longitude first. -/
theorem axis_reversal_between_spec (l r : Gen.iso19111.model.GeographicCRS ℝ) (h : axis_reversal_between l r = true) :
    coordinate_systems_equivalent l r = false ∧
      ((latitude_first l = some true ∧ latitude_first r = some false) ∨
        (latitude_first l = some false ∧ latitude_first r = some true)) := by
  unfold axis_reversal_between at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, ?_⟩
  rcases hl : latitude_first l with _ | ⟨_ | _⟩ <;> rcases hr : latitude_first r with _ | ⟨_ | _⟩ <;>
    simp [hl, hr] at h2 ⊢

end ProjModel.Gen.iso19111.geodetic_ops
