import ProjProofs.Iso.Equiv
import ProjModel.Gen.iso19111.equiv.s05

/-! # `iso19111::equiv`: parameters, epochs, meridians, ellipsoid numbers, axes -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

theorem parameter_equivalent_refl (p : Parameter ℝ) : parameter_equivalent p p = true := by
  unfold parameter_equivalent
  cases h : Parameter.value' p <;> simp

theorem parameter_equivalent_comm (p q : Parameter ℝ) : parameter_equivalent p q = parameter_equivalent q p := by
  unfold parameter_equivalent
  cases Parameter.value' p <;> cases Parameter.value' q <;> simp [eq_comm]

/-- A missing epoch on one side only is accepted by every criterion but `Strict`. -/
theorem epoch_missing (t : ℝ) (c : Equivalence) :
    (epoch_equivalent (some t) none c = true ↔ c ≠ .Strict) ∧ (epoch_equivalent none (some t) c = true ↔ c ≠ .Strict) := by
  simp [epoch_equivalent]

theorem epoch_equivalent_refl (e : Option ℝ) (c : Equivalence) : epoch_equivalent e e c = true := by
  cases e
  · rfl
  · unfold epoch_equivalent
    simp only
    split_ifs
    · simp
    · exact close_si_refl _ _ (by norm_num)

/-- Under `Strict`, epochs are the same or both absent. -/
theorem epoch_strict_iff (a b : Option ℝ) : epoch_equivalent a b .Strict = true ↔ a = b := by
  cases a <;> cases b <;> simp [epoch_equivalent]

/-- Under `Strict`, meridians within `1e-12` rad in longitude, or nothing. -/
theorem meridian_strict_longitude (a b : PrimeMeridian ℝ) (h : meridian_equivalent a b = true) :
    |a.longitude'.si_value - b.longitude'.si_value| ≤ 1e-12 := by
  have l : (1.0e-12 : ℝ) = 1e-12 := by norm_num
  unfold meridian_equivalent meridian_equivalent_criterion at h
  simp only [if_true, Bool.and_eq_true, decide_eq_true_eq, num_abs, num_sub, num_le, num_ofScientific, l] at h
  exact h.2

/-- The ellipsoid numbers of one ellipsoid match themselves, whatever its name, unless a "Clarke 1880 mod." has a null
axis or no flattening. -/
theorem ellipsoid_parameters_refl (e : Ellipsoid ℝ)
    (h : e.name = "Clarke 1880 mod." → e.semi_major_axis.si_value ≠ 0 ∧ e.inverse_flattening' ≠ 0) :
    ellipsoid_parameters_match e e = true := by
  have z : (0 : ℝ) ≤ 1.0e-10 := by norm_num
  unfold ellipsoid_parameters_match
  simp only [id_run, id_pure, or_self, num_sub, num_abs, num_mul, num_lt, num_le, num_gt, sub_self, abs_zero]
  split_ifs with n a
  · obtain ⟨x, y⟩ := h n
    have p : (0:ℝ) < 1.0e-8 := by norm_num
    have q : (0:ℝ) < 1.0e-5 := by norm_num
    simp only [num_ofScientific, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨mul_pos (by simpa using p) (abs_pos.mpr x), mul_pos (by simpa using q) (abs_pos.mpr y)⟩
  · exact absurd a (not_lt.mpr (mul_nonneg (by simpa [num_ofScientific] using z) (abs_nonneg _)))
  · rw [decide_eq_true_eq]
    refine mul_nonneg (by simpa [num_ofScientific] using z) ?_
    exact le_trans (abs_nonneg _) (le_max_left _ _)

theorem axis_direction_unit_comm (a b : Axis ℝ) : axis_direction_unit a b = axis_direction_unit b a := by
  unfold axis_direction_unit
  cases meridian_value a <;> cases meridian_value b <;> simp [eq_comm]

theorem axis_direction_unit_refl (a : Axis ℝ) : axis_direction_unit a a = true := by
  unfold axis_direction_unit
  cases meridian_value a <;> simp

/-- Axes in metres and in feet are never the same in direction and unit. -/
theorem metre_is_not_foot (a b : Axis ℝ) (ha : a.unit' = UnitOfMeasure.metre) (hb : b.unit' = UnitOfMeasure.foot) :
    direction_and_unit a b = false ∧ axis_direction_unit a b = false := by
  have n : ¬ |(1.0:ℝ) - 0.3048| ≤ 1.0e-10 * |(1.0:ℝ)| := by
    rw [not_le, abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]; norm_num
  constructor
  · unfold direction_and_unit
    simp only [ha, hb, UnitOfMeasure.conversion_to_si, UnitOfMeasure.metre, UnitOfMeasure.foot, num_abs, num_sub, num_mul,
      num_le, num_ofScientific]
    rw [Bool.and_eq_false_iff]; right
    exact decide_eq_false (by simpa only [num_ofScientific] using n)
  · simp [axis_direction_unit, ha, hb, UnitOfMeasure.metre, UnitOfMeasure.foot, UnitOfMeasure.name']

end ProjModel.Gen.iso19111.equiv
