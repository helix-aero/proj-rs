import ProjProofs.LemmasC
import ProjModel.Gen.projections.conversions.s02

/-! # The calendar of `unitconvert`: leap years, month lengths, the count of the days and back -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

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

/-- The day of a date: the count of the code, in whole days from 1858-11-17. -/
def dayOf (y m d : ℤ) : ℤ :=
  let y' := if m ≤ 2 then y - 1 else y
  let m' := if m ≤ 2 then m + 9 else m - 3
  365 * y' + y' / 4 - y' / 100 + y' / 400 + (153 * m' + 2) / 5 + d - 1 - 678881

theorem year_of_era (yoe doy : ℤ) (h1 : 0 ≤ yoe) (h2 : yoe ≤ 399) (h3 : 0 ≤ doy) (h4 : doy ≤ 365)
    (h5 : doy = 365 → (yoe + 1) % 4 = 0 ∧ ((yoe + 1) % 100 ≠ 0 ∨ (yoe + 1) % 400 = 0)) (doe : ℤ)
    (e : doe = 365 * yoe + yoe / 4 - yoe / 100 + doy) :
    (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 = yoe ∧ 0 ≤ doe ∧ doe < 146097 := by
  refine ⟨?_, by omega, by omega⟩
  interval_cases yoe <;> omega

theorem leap_iff (y : ℤ) : is_leap_year (α := ℝ) y = true ↔ (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0 := by
  simp only [is_leap_year, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq, ← Int.dvd_iff_tmod_eq_zero]
  omega

theorem civil_of_day (y m d : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 12) (h3 : 1 ≤ d) (h4 : d ≤ days_in_month (α := ℝ) y m)
    (l : -1000000 ≤ y) (u : y ≤ 1000000) : mjd_to_civil (α := ℝ) (dayOf y m d) = (y, m, d) := by
  have leap := leap_iff y
  set y' := if m ≤ 2 then y - 1 else y with hy'
  set m' := if m ≤ 2 then m + 9 else m - 3 with hm'
  set doy := (153 * m' + 2) / 5 + d - 1 with hdoy
  have hm1 : 0 ≤ m' ∧ m' ≤ 11 := by omega
  have hd : 0 ≤ doy ∧ doy ≤ 365 ∧ (doy = 365 → m = 2 ∧ ((y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0)) ∧
      (5 * doy + 2) / 153 = m' := by
    unfold days_in_month clamped_month at h4
    rw [← leap]
    interval_cases m <;> simp at h4 hm' <;> (try split_ifs at h4 with hl) <;> simp only [hdoy, hm'] <;>
      (refine ⟨by omega, by omega, ?_, by omega⟩) <;> intro h <;> first | omega | exact ⟨trivial, hl⟩
  obtain ⟨d0, d1, d2, d3⟩ := hd
  obtain ⟨e1, e2, e3⟩ := year_of_era (y' % 400) doy (by omega) (by omega) d0 d1 (fun h => by have := d2 h; omega) _ rfl
  set doe := 365 * (y' % 400) + y' % 400 / 4 - y' % 400 / 100 + doy with hdoe
  have hday : dayOf y m d + 678881 = 146097 * (y' / 400) + doe := by
    have a4 : y' / 4 = 100 * (y' / 400) + y' % 400 / 4 := by omega
    have a100 : y' / 100 = 4 * (y' / 400) + y' % 400 / 100 := by omega
    have a0 := Int.emod_add_mul_ediv y' 400
    simp only [dayOf, ← hy', ← hm', a4, a100]; omega
  have q1 : (dayOf y m d + 678881) / 146097 = y' / 400 := by omega
  have q2 : (dayOf y m d + 678881) % 146097 = doe := by omega
  unfold mjd_to_civil
  simp only [show ∀ a b : ℤ, Int.ediv a b = a / b from fun _ _ => rfl, show ∀ a b : ℤ, Int.emod a b = a % b from fun _ _ => rfl, q1, q2]
  have t (a b : ℤ) (h : 0 ≤ a) : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg h
  rw [t doe _ e2, t doe _ e2, t doe _ e2, t _ 365 (by omega), e1, t (y' % 400) _ (by omega), t (y' % 400) _ (by omega),
    show doe - (365 * (y' % 400) + y' % 400 / 4 - y' % 400 / 100) = doy by omega, t _ 153 (by omega), d3, t _ 5 (by omega)]
  have small (v : ℤ) (h : -(2 ^ 31) ≤ v ∧ v ≤ 2 ^ 31 - 1) :
      (if (-(2 ^ 31)) ≤ v ∧ v ≤ (2 ^ 31 - 1) then Except.ok v else Except.error () : Except Unit ℤ).toOption.getD default = v := by
    rw [ite_eq_left h]; rfl
  have hd31 : d ≤ 366 := by omega
  by_cases hm2 : m ≤ 2
  · have : ¬ m' < 10 := by omega
    simp only [this, ite_false]
    rw [small _ (by omega), small _ (by omega), small _ (by omega)]
    simp only [Prod.mk.injEq]; omega
  · have : m' < 10 := by omega
    simp only [this, ite_true]
    rw [small _ (by omega), small _ (by omega), small _ (by omega)]
    simp only [Prod.mk.injEq]; omega

/-- Days of the months before `m`. -/
noncomputable def monthStart (y m : ℤ) : ℤ := ∑ k ∈ Finset.Ico 1 m, days_in_month (α := ℝ) y k

theorem monthStart_1 (y : ℤ) : monthStart y 1 = 0 := by simp [monthStart]
theorem monthStart_succ (y m : ℤ) (h : 1 ≤ m) : monthStart y (m + 1) = monthStart y m + days_in_month (α := ℝ) y m := by
  unfold monthStart
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert (by simp)]
  ring

/-- The count is the one of the calendar: the months before the date, and the day. -/
theorem dayOf_month (y m d : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 12) : dayOf y m d = dayOf y 1 1 + monthStart y m + d - 1 := by
  have leap := leap_iff y
  have key : ∀ k : ℕ, k ≤ 11 → dayOf y (1 + k) 1 = dayOf y 1 1 + monthStart y (1 + k) := by
    intro k
    induction k with
    | zero => intro _; simp [monthStart_1]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      push_cast at ih ⊢
      rw [← add_assoc, monthStart_succ _ _ (by omega), ← add_assoc, ← ih]
      unfold days_in_month clamped_month
      have : k ≤ 10 := by omega
      by_cases hl : is_leap_year (α := ℝ) y = true
      · have hl' := leap.mp hl
        interval_cases k <;> simp [hl, dayOf] <;> omega
      · have hl' : ¬ ((y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0) := fun h => hl (leap.mpr h)
        interval_cases k <;> simp [hl, dayOf] <;> omega
  have := key (m - 1).toNat (by omega)
  rw [show 1 + ((m - 1).toNat : ℤ) = m by omega] at this
  have e : dayOf y m d = dayOf y m 1 + d - 1 := by simp only [dayOf]; ring
  omega

/-- A year later, `days_in_year` days more. -/
theorem dayOf_year (y : ℤ) : dayOf (y + 1) 1 1 = dayOf y 1 1 + days_in_year (α := ℝ) y := by
  have leap := leap_iff y
  unfold days_in_year
  by_cases hl : is_leap_year (α := ℝ) y = true
  · have hl' := leap.mp hl
    simp [hl, dayOf]; omega
  · have hl' : ¬ ((y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0) := fun h => hl (leap.mpr h)
    simp [hl, dayOf]; omega

theorem civil_eq (y m d : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 12) (h3 : 1 ≤ d) (h4 : d ≤ days_in_month (α := ℝ) y m)
    (l : -1000000 ≤ y) (u : y ≤ 1000000) : civil_to_mjd (α := ℝ) y m d = (dayOf y m d : ℝ) := by
  have hc : clamped_month (α := ℝ) m = m := by
    unfold clamped_month; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have h5 : d ≤ 31 := by
    unfold days_in_month at h4
    simp only at h4
    split at h4 <;> (try split_ifs at h4) <;> (try split at h4) <;> omega
  have t (a b : ℤ) (h : 0 ≤ a) : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg h
  unfold civil_to_mjd f64_from_day
  simp only [hc, ite_eq_right (show ¬ (d < 0 ∨ d > days_in_month (α := ℝ) y m) by omega), num_ofInt,
    show ∀ a b : ℤ, Int.ediv a b = a / b from fun _ _ => rfl]
  have e : 365 * (if m ≤ 2 then (y - 1, m + 9) else (y, m - 3)).1 + (if m ≤ 2 then (y - 1, m + 9) else (y, m - 3)).1 / 4 -
        (if m ≤ 2 then (y - 1, m + 9) else (y, m - 3)).1 / 100 + (if m ≤ 2 then (y - 1, m + 9) else (y, m - 3)).1 / 400 +
        (153 * (if m ≤ 2 then (y - 1, m + 9) else (y, m - 3)).2 + 2).tdiv 5 + d - 1 - 678881 = dayOf y m d := by
    unfold dayOf
    by_cases hm : m ≤ 2
    · simp only [hm, ite_true]; rw [t _ _ (by omega)]
    · simp only [hm, ite_false]; rw [t _ _ (by omega)]
  rw [e, ite_eq_left]
  · rfl
  · simp only [dayOf]; constructor <;> split_ifs <;> omega

/-- Every day is the one of a date of the calendar. -/
theorem day_has_date (n : ℤ) (l : -300000000 ≤ n) (u : n ≤ 300000000) : ∃ y m d : ℤ, -1000000 ≤ y ∧ y ≤ 1000000 ∧ 1 ≤ m ∧ m ≤ 12 ∧
    1 ≤ d ∧ d ≤ days_in_month (α := ℝ) y m ∧ n = dayOf y m d := by
  -- the year, then the month
  have bound (y : ℤ) : 365 * y - 678881 - 366 + y / 4 - y / 100 + y / 400 ≤ dayOf y 1 1 ∧
      dayOf y 1 1 ≤ 365 * y - 678881 + 366 + y / 4 - y / 100 + y / 400 := by
    simp only [dayOf]; norm_num; omega
  obtain ⟨y, y1, y2⟩ : ∃ y : ℤ, dayOf y 1 1 ≤ n ∧ n < dayOf (y + 1) 1 1 := by
    have mono (y : ℤ) : dayOf y 1 1 < dayOf (y + 1) 1 1 := by
      rw [dayOf_year]; unfold days_in_year; split_ifs <;> omega
    obtain ⟨y, h, hy⟩ := Int.exists_greatest_of_bdd (P := fun y => dayOf y 1 1 ≤ n)
      ⟨1000000, fun z hz => by have := bound z; omega⟩ ⟨-1000000, by have := bound (-1000000); omega⟩
    exact ⟨y, h, by by_contra hc; have := hy (y + 1) (by omega); omega⟩
  have hy : -1000000 ≤ y ∧ y ≤ 1000000 := by have := bound y; have := bound (y + 1); omega
  have mb (k : ℤ) (h1 : 1 ≤ k) : monthStart y k < monthStart y (k + 1) := by
    rw [monthStart_succ y k h1]
    unfold days_in_month; simp only
    split <;> (try split_ifs) <;> (try split) <;> omega
  obtain ⟨m, m1, m2⟩ : ∃ m : ℤ, (1 ≤ m ∧ m ≤ 12 ∧ dayOf y 1 1 + monthStart y m ≤ n) ∧ n < dayOf y 1 1 + monthStart y (m + 1) := by
    obtain ⟨m, h, hm⟩ := Int.exists_greatest_of_bdd (P := fun m => 1 ≤ m ∧ m ≤ 12 ∧ dayOf y 1 1 + monthStart y m ≤ n)
      ⟨12, fun z hz => hz.2.1⟩ ⟨1, le_refl _, by norm_num, by rw [monthStart_1]; omega⟩
    refine ⟨m, h, ?_⟩
    by_contra hc
    by_cases h12 : m = 12
    · subst h12
      have e : dayOf (y + 1) 1 1 = dayOf y 1 1 + monthStart y 13 := by
        have a := dayOf_month y 12 1 (by norm_num) (by norm_num)
        have b := monthStart_succ y 12 (by norm_num)
        have c : dayOf (y + 1) 1 1 = dayOf y 12 1 + 31 := by simp only [dayOf]; norm_num; omega
        have d : days_in_month (α := ℝ) y 12 = 31 := by simp [days_in_month, clamped_month]
        norm_num at b
        omega
      norm_num at hc; omega
    · have := hm (m + 1) ⟨by omega, by omega, by omega⟩; omega
  refine ⟨y, m, n - dayOf y 1 1 - monthStart y m + 1, hy.1, hy.2, m1.1, m1.2.1, by omega, ?_, ?_⟩
  · rw [monthStart_succ y m m1.1] at m2; omega
  · rw [dayOf_month y m _ m1.1 m1.2.1]; ring

/-- The day comes back from its date. -/
theorem day_of_civil (n : ℤ) (l : -300000000 ≤ n) (u : n ≤ 300000000) : ∃ y m d : ℤ, mjd_to_civil (α := ℝ) n = (y, m, d) ∧
    -1000000 ≤ y ∧ y ≤ 1000000 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ days_in_month (α := ℝ) y m ∧ n = dayOf y m d := by
  obtain ⟨y, m, d, a, b, c, e, f, g, rfl⟩ := day_has_date n l u
  exact ⟨y, m, d, civil_of_day y m d c e f g a b, a, b, c, e, f, g, rfl⟩

end ProjModel.Gen.projections.conversions
