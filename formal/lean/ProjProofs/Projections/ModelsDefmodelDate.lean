import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s02

/-! # `defmodel`: the decimal year of an ISO 8601 date -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.defmodel

open LotC

/-- Days before the month plus the day stay inside the year. -/
private theorem days_bound (leap : Bool) (m d : ℤ) (m0 : 0 ≤ m) (m1 : m ≤ 11) (d0 : 1 ≤ d)
    (d1 : d ≤ Rs.idx (if leap = true then #[(31 : ℤ), 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
      else #[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]) m) :
    0 ≤ (d - 1 + Rs.sumI (Rs.slice (if leap = true then #[(31 : ℤ), 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
      else #[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]) 0 m)) ∧
    (d - 1 + Rs.sumI (Rs.slice (if leap = true then #[(31 : ℤ), 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
      else #[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]) 0 m)) + 1 ≤ (if leap = true then 366 else 365) := by
  cases leap <;> interval_cases m <;> simp [Rs.idx, Rs.sumI, Rs.slice] at d1 ⊢ <;> omega

/-- A date that is read gives a value between some year from 1582 on and the next one. -/
theorem iso8601_in_year (text : String) (y : ℝ) (h : iso8601_to_decimal_year text = some y) :
    ∃ year : ℤ, 1582 ≤ year ∧ (year : ℝ) ≤ y ∧ y ≤ year + 1 := by
  unfold iso8601_to_decimal_year at h
  simp only at h
  by_cases shape : ((((((Int.ofNat (Rs.bytes text).size ≠ 20 ∨ Rs.idx (Rs.bytes text) 4 ≠ 45) ∨ Rs.idx (Rs.bytes text) 7 ≠ 45) ∨
      Rs.idx (Rs.bytes text) 10 ≠ 84) ∨ Rs.idx (Rs.bytes text) 13 ≠ 58) ∨ Rs.idx (Rs.bytes text) 16 ≠ 58) ∨ Rs.idx (Rs.bytes text) 19 ≠ 90)
  · rw [ite_eq_left shape] at h
    simp at h
  rw [ite_eq_right shape] at h
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨year, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨month, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨day, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hour, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨minute, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨second, -, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases range : ((((year < 1582 ∨ ¬(decide (1 ≤ month) && decide (month ≤ 12)) = true) ∨
      ¬(decide (1 ≤ day) && decide (day ≤ 31)) = true) ∨ ¬(decide (0 ≤ hour) && decide (hour < 24)) = true) ∨
      ¬(decide (0 ≤ minute) && decide (minute < 60)) = true) ∨ ¬(decide (0 ≤ second) && decide (second < 61)) = true
  · rw [ite_eq_left range] at h
    simp at h
  rw [ite_eq_right range] at h
  simp only [not_or, Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_not, not_lt] at range
  obtain ⟨⟨⟨⟨⟨y0, mo⟩, da⟩, ho⟩, mi⟩, se⟩ := range
  obtain ⟨idx, hidx, h⟩ := Option.bind_eq_some_iff.mp h
  have c : 0 ≤ month - 1 ∧ month - 1 ≤ 2 ^ 64 - 1 := by omega
  rw [ite_eq_left c] at hidx
  simp only [Except.toOption, Option.some.injEq] at hidx
  subst hidx
  generalize (decide (year.tmod 4 = 0) && decide (year.tmod 100 ≠ 0) || decide (year.tmod 400 = 0)) = leap at h
  by_cases inMonth : day > Rs.idx (if leap = true then #[(31 : ℤ), 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
      else #[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]) (month - 1)
  · rw [ite_eq_left inMonth] at h
    simp at h
  rw [ite_eq_right inMonth, Option.some.injEq] at h
  obtain ⟨n0, n1⟩ := days_bound leap (month - 1) day (by omega) (by omega) da.1 (not_lt.mp inMonth)
  generalize day - 1 + Rs.sumI (Rs.slice (if leap = true then #[(31 : ℤ), 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    else #[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]) 0 (month - 1)) = n at h n0 n1
  refine ⟨year, y0, ?_⟩
  have cast : ∀ k : ℤ, (Num.ofInt k : ℝ) = k := fun _ => rfl
  simp only [cast] at h
  have a0 : (0 : ℝ) ≤ n := by exact_mod_cast n0
  have b0 : (0 : ℝ) ≤ hour := by exact_mod_cast ho.1
  have b1 : (hour : ℝ) ≤ 23 := by exact_mod_cast (show hour ≤ 23 by omega)
  have c0 : (0 : ℝ) ≤ minute := by exact_mod_cast mi.1
  have c1 : (minute : ℝ) ≤ 59 := by exact_mod_cast (show minute ≤ 59 by omega)
  have d0 : (0 : ℝ) ≤ second := by exact_mod_cast se.1
  have d1 : (second : ℝ) ≤ 60 := by exact_mod_cast (show second ≤ 60 by omega)
  have e1 : (86400.0 : ℝ) = 86400 := by norm_num
  have e2 : (3600.0 : ℝ) = 3600 := by norm_num
  have e3 : (60.0 : ℝ) = 60 := by norm_num
  have e4 : (366.0 : ℝ) = 366 := by norm_num
  have e5 : (365.0 : ℝ) = 365 := by norm_num
  simp only [e1, e2, e3, e4, e5] at h
  subst h
  have frac : ∀ s L : ℝ, 0 < L → 0 ≤ s → s ≤ L → (year : ℝ) ≤ year + s / L ∧ (year : ℝ) + s / L ≤ year + 1 := by
    intro s L hL h0 h1
    have q0 := div_nonneg h0 hL.le
    have q1 : s / L ≤ 1 := (div_le_one hL).mpr h1
    constructor <;> linarith
  cases leap <;> simp only [Bool.false_eq_true, ite_false, ite_true] at n1 ⊢
  · have a1 : (n : ℝ) ≤ 364 := by exact_mod_cast (show n ≤ 364 by omega)
    exact frac _ _ (by norm_num) (by linarith) (by linarith)
  · have a1 : (n : ℝ) ≤ 365 := by exact_mod_cast (show n ≤ 365 by omega)
    exact frac _ _ (by norm_num) (by linarith) (by linarith)

end ProjModel.Gen.projections.models.defmodel
