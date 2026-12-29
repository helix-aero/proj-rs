import ProjProofs.LemmasC
import ProjModel.Gen.projections.conversions.s02

/-! # Leap years, month lengths and the checked casts of `unitconvert` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.conversions

open LotC

theorem is_leap_year_iff (α : Type) [Num α] (y : ℤ) :
    is_leap_year (α := α) y = true ↔ (4 ∣ y ∧ ¬ (100 : ℤ) ∣ y) ∨ (400 : ℤ) ∣ y := by
  simp only [is_leap_year, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Int.dvd_iff_tmod_eq_zero]

/-- The Gregorian cycle. -/
theorem is_leap_year_period (α : Type) [Num α] (y : ℤ) : is_leap_year (α := α) (y + 400) = is_leap_year (α := α) y := by
  rw [Bool.eq_iff_iff, is_leap_year_iff, is_leap_year_iff]
  omega

/-- Out-of-range months are December, month 0 is January. -/
theorem clamped_month_spec (α : Type) [Num α] (m : ℤ) :
    clamped_month (α := α) m = (if m = 0 then 1 else if 1 ≤ m ∧ m ≤ 12 then m else 12) ∧
      1 ≤ clamped_month (α := α) m ∧ clamped_month (α := α) m ≤ 12 := by
  unfold clamped_month
  split_ifs <;> omega

/-- The checked `as i32` after `floor`: the floor when it fits, else 0. -/
theorem floor_i32_spec (x : ℝ) :
    floor_i32 x = if -(2 ^ 31) ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ 2 ^ 31 - 1 then ⌊x⌋ else 0 := by
  unfold floor_i32
  simp only [num_floor, num_isFinite, num_ofInt, num_lt, num_gt, id_run, id_pure, if_true, not_true, false_or,
    Int.cast_lt]
  by_cases h : -(2 ^ 31) ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ 2 ^ 31 - 1
  · rw [if_pos h, if_neg (by omega)]
    exact satInt_int _ _ _ h.1 h.2
  · rw [if_neg h, if_pos (by omega)]

/-- The integer `lround` gives: the nearest one, halves away from zero. -/
noncomputable def lroundZ (x : ℝ) : ℤ := if 0 ≤ x then ⌊x + 1 / 2⌋ else ⌈x - 1 / 2⌉

theorem lroundZ_near (x : ℝ) : |x - lroundZ x| ≤ 1 / 2 := by
  unfold lroundZ
  rw [abs_le]
  split_ifs
  · have h1 := Int.floor_le (x + 1 / 2)
    have h2 := Int.lt_floor_add_one (x + 1 / 2)
    constructor <;> linarith
  · have h1 := Int.le_ceil (x - 1 / 2)
    have h2 := Int.ceil_lt_add_one (x - 1 / 2)
    constructor <;> linarith

theorem round_real (x : ℝ) : Num.round x = (lroundZ x : ℝ) := by
  show Real'.round x = _
  unfold Real'.round lroundZ
  split_ifs <;> rfl

theorem lround_i32_spec (x : ℝ) :
    lround_i32 x = if -(2 ^ 31) ≤ lroundZ x ∧ lroundZ x ≤ 2 ^ 31 - 1 then lroundZ x else 0 := by
  unfold lround_i32
  simp only [round_real, num_isFinite, num_ofInt, num_lt, num_gt, id_run, id_pure, if_true, not_true, false_or,
    Int.cast_lt]
  by_cases h : -(2 ^ 31) ≤ lroundZ x ∧ lroundZ x ≤ 2 ^ 31 - 1
  · rw [if_pos h, if_neg (by omega)]
    exact satInt_int _ _ _ h.1 h.2
  · rw [if_neg h, if_pos (by omega)]

end ProjModel.Gen.projections.conversions
