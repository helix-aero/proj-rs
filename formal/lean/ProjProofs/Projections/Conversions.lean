import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.conversions.s02
import ProjProofs.Core.Plan

/-! # `conversions`: `unitconvert`, `push`, `pop`, `set`, `noop`, and the calendars -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.conversions

open LotC

/-! ## Calendars -/

noncomputable abbrev diy (y : ℤ) : ℤ := days_in_year (α := ℝ) y
noncomputable abbrev dim (y m : ℤ) : ℤ := days_in_month (α := ℝ) y m

theorem diy_pos (y : ℤ) : 365 ≤ diy y ∧ diy y ≤ 366 := by
  unfold diy days_in_year; split_ifs <;> omega

/-- Days from 1859-01-01 to the first of January of `y`, counted from it as MJD 45. -/
noncomputable def yearStart (y : ℤ) : ℤ := 45 + ∑ k ∈ Finset.Ico 1859 y, diy k

theorem yearStart_0 : yearStart 1859 = 45 := by simp [yearStart]

theorem yearStart_succ (y : ℤ) (h : 1859 ≤ y) : yearStart (y + 1) = yearStart y + diy y := by
  unfold yearStart
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert (by simp)]
  ring

theorem yearStart_lb (y : ℤ) (h : 1859 ≤ y) : 45 + 365 * (y - 1859) ≤ yearStart y := by
  induction y, h using Int.leInduction with
  | base => simp [yearStart_0]
  | succ y h ih => rw [yearStart_succ y h]; have := diy_pos y; omega

theorem yearStart_ub (y : ℤ) (h : 1859 ≤ y) : yearStart y ≤ 45 + 366 * (y - 1859) := by
  induction y, h using Int.leInduction with
  | base => simp [yearStart_0]
  | succ y h ih => rw [yearStart_succ y h]; have := diy_pos y; omega

theorem yearStart_mono {a b : ℤ} (ha : 1859 ≤ a) (h : a ≤ b) : yearStart a ≤ yearStart b := by
  induction b, h using Int.leInduction with
  | base => rfl
  | succ y h ih => rw [yearStart_succ y (by omega)]; have := diy_pos y; omega

theorem yearStart_inj {a b : ℤ} {x : ℝ} (ha : 1859 ≤ a) (hb : 1859 ≤ b)
    (h1 : (yearStart a : ℝ) ≤ x) (h2 : x < yearStart (a + 1)) (h3 : (yearStart b : ℝ) ≤ x) (h4 : x < yearStart (b + 1)) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := yearStart_mono (a := a + 1) (b := b) (by omega) (by omega)
    have : (yearStart (a + 1) : ℝ) ≤ yearStart b := by exact_mod_cast this
    linarith
  · have := yearStart_mono (a := b + 1) (b := a) (by omega) (by omega)
    have : (yearStart (b + 1) : ℝ) ≤ yearStart a := by exact_mod_cast this
    linarith

theorem lits : (-1.0e8 : ℝ) = -100000000 ∧ (1.0e8 : ℝ) = 100000000 ∧ (-10000.0 : ℝ) = -10000 ∧ (10000.0 : ℝ) = 10000 := by
  norm_num

/-- `decimalyear_to_mjd` from 1859 to 10000: the start of the year, and the fraction of its days. -/
theorem decimalyear_to_mjd_eq (d : ℝ) (h1 : 1859 ≤ d) (h2 : d ≤ 10000) :
    decimalyear_to_mjd d = yearStart ⌊d⌋ + (d - ⌊d⌋) * diy ⌊d⌋ := by
  have hy : (1859 : ℤ) ≤ ⌊d⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have hy2 : ⌊d⌋ ≤ 10000 := by have := Int.floor_mono h2; simpa using this
  have hfl : floor_i32 d = ⌊d⌋ := by
    unfold floor_i32
    simp only [num_floor, num_isFinite, num_ofInt, num_lt, num_gt, id_run, id_pure, if_true, not_true, false_or]
    have e1 : ¬ ((⌊d⌋ : ℝ) < ((-(2 ^ 31) : ℤ) : ℝ)) := by rw [not_lt]; exact_mod_cast (by omega : (-(2 ^ 31) : ℤ) ≤ ⌊d⌋)
    have e2 : ¬ (((2 ^ 31 - 1 : ℤ) : ℝ) < (⌊d⌋ : ℝ)) := by rw [not_lt]; exact_mod_cast (by omega : ⌊d⌋ ≤ (2 ^ 31 - 1 : ℤ))
    rw [if_neg (by push Not; exact ⟨not_lt.mp e1, not_lt.mp e2⟩)]
    exact satInt_int _ _ _ (by omega) (by omega)
  unfold decimalyear_to_mjd
  simp only [num_ge, num_le, num_ofScientific, lits.2.2.1, lits.2.2.2, hfl]
  rw [if_neg (by push Not; constructor <;> linarith)]
  simp only [num_ofInt, num_add, num_mul, num_sub, id_bind]
  set y := ⌊d⌋
  refine while_inv Rs.loopFuel _ _
    (fun s : ℤ × ℝ => 1858 ≤ s.1 ∧ s.1 < y ∧ s.2 = (yearStart y : ℝ) - (yearStart (s.1 + 1) - 45 - 365 * (s.1 + 1 - 1859)) + (d - y) * diy y)
    (fun s : ℤ × ℝ => s.2 = _) (fun s => (s.1 - 1858).toNat) ?_ ?_ ?_
  · refine ⟨by omega, by omega, ?_⟩
    simp only [sub_add_cancel]
    push_cast; norm_num; ring
  · simp only [Rs.loopFuel]; omega
  · rintro - ⟨yr, mjd⟩ ⟨a1, a2, a3⟩
    simp only at a1 a2 a3
    by_cases hc : yr > 1858
    · right
      simp only [hc, not_true, if_false]
      have e := yearStart_succ yr (by omega)
      have hd : diy yr = 365 + (if is_leap_year (α := ℝ) yr = true then 1 else 0) := by
        unfold diy days_in_year; split_ifs <;> rfl
      by_cases hl : is_leap_year (α := ℝ) yr = true
      · refine ⟨(yr - 1, mjd + 1.0), by simp [hl], ⟨by simp only; omega, by simp only; omega, ?_⟩, by simp only; omega⟩
        simp only [sub_add_cancel, a3, e, hd, hl]; push_cast; norm_num; ring
      · refine ⟨(yr - 1, mjd), by simp [hl], ⟨by simp only; omega, by simp only; omega, ?_⟩, by simp only; omega⟩
        simp only [sub_add_cancel, a3, e, hd, hl]; push_cast; norm_num; ring
    · left
      refine ⟨(yr, mjd), by simp [hc], ?_⟩
      have : yr = 1858 := by omega
      subst this
      simp only [a3]; norm_num [yearStart_0]

/-- `mjd_to_decimalyear` from 1859 on: the year the day is in, and its fraction. -/
theorem mjd_to_decimalyear_spec (mjd : ℝ) (h1 : 45 ≤ mjd) (h2 : mjd ≤ 100000000) :
    ∃ y : ℤ, 1859 ≤ y ∧ (yearStart y : ℝ) ≤ mjd ∧ mjd < yearStart (y + 1) ∧
      mjd_to_decimalyear mjd = y + (mjd - yearStart y) / diy y := by
  unfold mjd_to_decimalyear
  simp only [num_ge, num_le, num_ofScientific, lits.1, lits.2.1, num_isFinite]
  rw [if_neg (by simp; constructor <;> linarith)]
  simp only [num_ofInt, num_add, num_mul, num_sub, num_div, id_bind]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : s.1 = none ∧ 1859 < s.2.1 ∧ (s.2.2 : ℝ) = yearStart s.2.1 ∧ (yearStart (s.2.1 - 1) : ℝ) ≤ mjd ∧ mjd < s.2.2 := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _
      (fun s : Option ℝ × ℤ × ℝ => s.1 = none ∧ 1859 ≤ s.2.1 ∧ s.2.2 = yearStart s.2.1 ∧
        ((1859 < s.2.1 ∧ (yearStart (s.2.1 - 1) : ℝ) ≤ mjd) ∨ s.2.1 = 1859))
      (fun s : Option ℝ × ℤ × ℝ => s.1 = none ∧ 1859 < s.2.1 ∧ (s.2.2 : ℝ) = yearStart s.2.1 ∧
        (yearStart (s.2.1 - 1) : ℝ) ≤ mjd ∧ mjd < s.2.2)
      (fun s : Option ℝ × ℤ × ℝ => (300000 - s.2.1).toNat) ?_ ?_ ?_
    · exact ⟨rfl, le_refl _, by simp [yearStart_0], Or.inr rfl⟩
    · simp [Rs.loopFuel]
    · rintro - ⟨r, yr, it⟩ ⟨a0, a1, a2, a3⟩
      simp only at a0 a1 a2 a3
      subst a0
      by_cases hc : it ≤ mjd
      · have hyr : yr < 300000 := by
          by_contra hbig
          have := yearStart_lb yr a1
          have h3 : (100000000 : ℤ) < yearStart yr := by omega
          have : (100000000 : ℝ) < yearStart yr := by exact_mod_cast h3
          linarith
        right
        refine ⟨(none, yr + 1, it + (days_in_year (α := ℝ) yr : ℝ)), ?_, ⟨rfl, by simp only; omega, ?_, Or.inl ⟨by simp only; omega, ?_⟩⟩, by simp only; omega⟩
        · simp only [hc, not_true, if_false, if_neg (not_le.mpr hyr : ¬ (yr ≥ 300000)), id_pure]
        · simp only [yearStart_succ yr a1, a2]; push_cast; rfl
        · simp only [add_sub_cancel_right]; rw [← a2]; exact hc
      · left
        refine ⟨(none, yr, it), by simp only [hc, not_false_eq_true, if_true, id_pure], ?_⟩
        rcases a3 with ⟨a3, a4⟩ | a3
        · exact ⟨rfl, a3, a2, a4, not_le.mp hc⟩
        · exfalso; subst a3; rw [a2, yearStart_0] at hc; norm_num at hc; linarith
  obtain ⟨r, y, it⟩ := s
  obtain ⟨k0, k1, k2, k3, k4⟩ := key
  simp only at k0 k1 k2 k3 k4
  subst k0
  have e := yearStart_succ (y - 1) (by omega)
  rw [sub_add_cancel] at e
  refine ⟨y - 1, by omega, k3, by rw [sub_add_cancel, ← k2]; exact k4, ?_⟩
  simp only [id_run, id_pure, k2, e]; push_cast; congr 3; ring

/-- Decimal year to MJD and back, from 1859 to 10000. -/
theorem decimalyear_round_trip (d : ℝ) (h1 : 1859 ≤ d) (h2 : d ≤ 10000) :
    mjd_to_decimalyear (decimalyear_to_mjd d) = d := by
  have hy : (1859 : ℤ) ≤ ⌊d⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have hy2 : ⌊d⌋ ≤ 10000 := by have := Int.floor_mono h2; simpa using this
  rw [decimalyear_to_mjd_eq d h1 h2]
  have f0 := Int.floor_le d
  have f1 := Int.lt_floor_add_one d
  set y := ⌊d⌋
  have hdi := diy_pos y
  have hd1 : (365 : ℝ) ≤ diy y := by exact_mod_cast hdi.1
  have hd2 : (diy y : ℝ) ≤ 366 := by exact_mod_cast hdi.2
  have l := yearStart_lb y hy
  have u := yearStart_ub y hy
  have l' : (45 : ℝ) ≤ yearStart y := by exact_mod_cast (by omega : (45 : ℤ) ≤ yearStart y)
  have u' : (yearStart y : ℝ) ≤ 3000000 := by exact_mod_cast (by omega : yearStart y ≤ 3000000)
  have e1 : (d - y) * diy y < diy y := by nlinarith
  have e0 : 0 ≤ (d - y) * diy y := by nlinarith
  obtain ⟨z, hz, z1, z2, z3⟩ := mjd_to_decimalyear_spec (yearStart y + (d - y) * diy y) (by linarith) (by linarith)
  have : z = y := yearStart_inj hz hy z1 z2 (by linarith) (by rw [yearStart_succ y hy]; push_cast; linarith)
  subst this
  rw [z3]
  field_simp
  ring

/-- MJD to decimal year and back, from 1859-01-01 to the year 10000. -/
theorem mjd_round_trip_decimalyear (mjd : ℝ) (h1 : 45 ≤ mjd) (h2 : mjd < yearStart 10000) :
    decimalyear_to_mjd (mjd_to_decimalyear mjd) = mjd := by
  have u := yearStart_ub 10000 (by norm_num)
  have u' : (yearStart 10000 : ℝ) ≤ 100000000 := by exact_mod_cast (by omega : yearStart 10000 ≤ 100000000)
  obtain ⟨y, hy, z1, z2, z3⟩ := mjd_to_decimalyear_spec mjd h1 (by linarith)
  have hd := diy_pos y
  have hd1 : (365 : ℝ) ≤ diy y := by exact_mod_cast hd.1
  rw [yearStart_succ y hy] at z2
  push_cast at z2
  have hylt : y < 10000 := by
    by_contra hc
    have := yearStart_mono (a := 10000) (b := y) (by norm_num) (by omega)
    have : (yearStart 10000 : ℝ) ≤ yearStart y := by exact_mod_cast this
    linarith
  have r0 : 0 ≤ (mjd - yearStart y) / diy y := div_nonneg (by linarith) (by linarith)
  have r1 : (mjd - yearStart y) / diy y < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hyR : (1859 : ℝ) ≤ y := by exact_mod_cast hy
  have hyR2 : (y : ℝ) + 1 ≤ 10000 := by exact_mod_cast hylt
  have hf : ⌊(y : ℝ) + (mjd - yearStart y) / diy y⌋ = y := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [z3, decimalyear_to_mjd_eq _ (by linarith) (by linarith), hf]
  field_simp
  ring

/-- Days of the months before `m`. -/
noncomputable def monthStart (y m : ℤ) : ℤ := ∑ k ∈ Finset.Ico 1 m, dim y k

theorem monthStart_1 (y : ℤ) : monthStart y 1 = 0 := by simp [monthStart]
theorem monthStart_succ (y m : ℤ) (h : 1 ≤ m) : monthStart y (m + 1) = monthStart y m + dim y m := by
  unfold monthStart
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert (by simp)]
  ring

theorem dim_range (y m : ℤ) : 28 ≤ dim y m ∧ dim y m ≤ 31 := by
  unfold dim days_in_month
  simp only
  split <;> (try split_ifs) <;> (try split) <;> omega

theorem monthStart_13 (y : ℤ) : monthStart y 13 = diy y := by
  rw [show (13 : ℤ) = 1+1+1+1+1+1+1+1+1+1+1+1+1 by norm_num]
  iterate 12 rw [monthStart_succ _ _ (by norm_num)]
  rw [monthStart_1]
  simp only [dim, days_in_month, clamped_month, diy, days_in_year]
  norm_num
  split_ifs <;> norm_num

theorem daynumber_eq (y m d : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 12) (h3 : 1 ≤ d) (h4 : d ≤ dim y m) :
    daynumber_in_year (α := ℝ) y m d = monthStart y m + d := by
  unfold daynumber_in_year
  have hc : clamped_month (α := ℝ) m = m := by
    unfold clamped_month; rw [if_neg (by omega), if_neg (by omega)]
  simp only [hc, id_bind]
  rw [if_neg (by have : d ≤ days_in_month (α := ℝ) y m := h4; omega)]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : s.1 = monthStart y m := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _ (fun s : ℤ × ℤ => 1 ≤ s.2 ∧ s.2 ≤ m ∧ s.1 = monthStart y s.2)
      (fun s : ℤ × ℤ => s.1 = monthStart y m) (fun s : ℤ × ℤ => (13 - s.2).toNat) ?_ ?_ ?_
    · exact ⟨le_refl _, h1, by simp [monthStart_1]⟩
    · simp [Rs.loopFuel]
    · rintro - ⟨a, c⟩ ⟨a1, a2, a3⟩
      simp only at a1 a2 a3
      by_cases hlt : c < m
      · right
        refine ⟨(a + days_in_month (α := ℝ) y c, c + 1), by simp [hlt], ⟨by simp only; omega, by simp only; omega, ?_⟩, by simp only; omega⟩
        simp only [monthStart_succ y c a1, a3]
      · left
        have : c = m := by omega
        exact ⟨(a, c), by simp [hlt], by subst this; exact a3⟩
  simp only [id_run, id_pure, key]

theorem floor_i32_int (x : ℝ) (n : ℤ) (h1 : (n : ℝ) ≤ x) (h2 : x < n + 1) (h3 : -(2 ^ 31) ≤ n) (h4 : n ≤ 2 ^ 31 - 1) :
    floor_i32 x = n := by
  have hf : ⌊x⌋ = n := by rw [Int.floor_eq_iff]; exact ⟨h1, h2⟩
  unfold floor_i32
  simp only [num_floor, num_isFinite, num_ofInt, num_lt, num_gt, id_run, id_pure, if_true, not_true, false_or, hf]
  have e1 : (((-(2 ^ 31) : ℤ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h3
  have e2 : (n : ℝ) ≤ ((2 ^ 31 - 1 : ℤ) : ℝ) := by exact_mod_cast h4
  rw [if_neg (by push Not; exact ⟨e1, e2⟩)]
  exact satInt_int _ _ _ h3 h4

/-- The day of a date `yyyymmdd` of the calendar, from 1859 on. -/
theorem yyyymmdd_to_mjd_eq (y m d : ℤ) (hy : 1859 ≤ y) (hy2 : y ≤ 200000) (h1 : 1 ≤ m) (h2 : m ≤ 12) (h3 : 1 ≤ d)
    (h4 : d ≤ dim y m) :
    yyyymmdd_to_mjd ((y : ℝ) * 10000 + m * 100 + d) = (yearStart y + monthStart y m + d - 1 : ℤ) := by
  have hd := (dim_range y m).2
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have m2 : (m : ℝ) ≤ 12 := by exact_mod_cast h2
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast h3
  have d2 : (d : ℝ) ≤ 31 := by exact_mod_cast (by omega : d ≤ 31)
  unfold yyyymmdd_to_mjd
  simp only [num_isFinite, not_true, if_false, num_ofScientific, num_div, num_mul, num_sub, num_ofInt, num_add,
    lits.2.2.2, show (100.0 : ℝ) = 100 by norm_num, id_bind]
  rw [floor_i32_int (((y : ℝ) * 10000 + m * 100 + d) / 10000) y (by rw [le_div_iff₀ (by norm_num)]; linarith)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith) (by omega) (by omega)]
  rw [floor_i32_int (((y : ℝ) * 10000 + m * 100 + d - y * 10000) / 100) m (by rw [le_div_iff₀ (by norm_num)]; linarith)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith) (by omega) (by omega)]
  rw [floor_i32_int ((y : ℝ) * 10000 + m * 100 + d - y * 10000 - m * 100) d (by linarith) (by linarith) (by omega) (by omega)]
  rw [if_neg (by simp; omega), daynumber_eq y m d h1 h2 h3 h4]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : s.1 = none ∧ (s.2.1 : ℝ) = ((yearStart y - 45 + monthStart y m + d : ℤ) : ℝ) := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _
      (fun s : Option ℝ × ℝ × ℤ × ℤ => s.1 = none ∧ 1858 ≤ s.2.2.1 ∧ s.2.2.1 < y ∧ s.2.2.2 = y - 1 - s.2.2.1 ∧
        s.2.1 = ((yearStart y - yearStart (s.2.2.1 + 1) + monthStart y m + d : ℤ) : ℝ))
      (fun s : Option ℝ × ℝ × ℤ × ℤ => s.1 = none ∧ (s.2.1 : ℝ) = ((yearStart y - 45 + monthStart y m + d : ℤ) : ℝ))
      (fun s : Option ℝ × ℝ × ℤ × ℤ => (s.2.2.1 - 1858).toNat) ?_ ?_ ?_
    · refine ⟨rfl, by simp only; omega, by simp only; omega, by simp only; omega, ?_⟩
      simp only [sub_add_cancel]; push_cast; ring
    · simp only [Rs.loopFuel]; omega
    · rintro - ⟨r, a, w, g⟩ ⟨a0, a1, a2, a3, a4⟩
      simp only at a0 a1 a2 a3 a4
      subst a0
      by_cases hlt : w > 1858
      · right
        refine ⟨(none, a + (days_in_year (α := ℝ) w : ℝ), w - 1, g + 1), ?_, ⟨rfl, by simp only; omega, by simp only; omega, by simp only; omega, ?_⟩, by simp only; omega⟩
        · simp only [hlt, not_true, if_false, if_neg (by omega : ¬ (g + 1 > 200000)), id_pure]
        · simp only [sub_add_cancel, a4, yearStart_succ w (by omega)]; push_cast; simp only [diy]; ring
      · left
        have : w = 1858 := by omega
        subst this
        refine ⟨(none, a, 1858, g), by simp [hlt], rfl, ?_⟩
        simp only [a4]; norm_num [yearStart_0]
  obtain ⟨r, a, w, g⟩ := s
  obtain ⟨k0, k1⟩ := key
  simp only at k0 k1
  subst k0
  simp only [id_run, id_pure, k1]
  push_cast; norm_num; ring

/-- The date of a day from 1859-01-01 on: a real date of the calendar, and the day is found back from it. -/
theorem mjd_to_yyyymmdd_spec (n : ℤ) (h1 : 45 ≤ n) (h2 : n < yearStart 200001) :
    ∃ y m d : ℤ, 1859 ≤ y ∧ y ≤ 200000 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ dim y m ∧
      mjd_to_yyyymmdd (n : ℝ) = (y : ℝ) * 10000 + m * 100 + d ∧ n = yearStart y + monthStart y m + d - 1 := by
  have ub := yearStart_ub 200001 (by norm_num)
  have hl : lround_i32 (n : ℝ) = n := by
    unfold lround_i32
    simp only [num_round_int, num_isFinite, num_ofInt, num_lt, num_gt, id_run, id_pure, if_true, not_true, false_or]
    have e1 : (((-(2 ^ 31) : ℤ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (by omega : -(2 ^ 31) ≤ n)
    have e2 : (n : ℝ) ≤ ((2 ^ 31 - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 ^ 31 - 1)
    rw [if_neg (by push Not; exact ⟨e1, e2⟩)]
    exact satInt_int _ _ _ (by omega) (by omega)
  unfold mjd_to_yyyymmdd
  simp only [hl, num_isFinite, not_true, if_false, if_neg (by omega : ¬ n < 0), id_bind, num_ofInt, num_mul, num_add,
    num_ofScientific, lits.2.2.2, show (100.0 : ℝ) = 100 by norm_num]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : s.1 = none ∧ 1859 < s.2.2 ∧ s.2.2 ≤ 200001 ∧ s.2.1 = yearStart s.2.2 ∧ yearStart (s.2.2 - 1) ≤ n ∧ n < s.2.1 := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _
      (fun s : Option ℝ × ℤ × ℤ => s.1 = none ∧ 1859 ≤ s.2.2 ∧ s.2.1 = yearStart s.2.2 ∧
        ((1859 < s.2.2 ∧ yearStart (s.2.2 - 1) ≤ n) ∨ s.2.2 = 1859))
      (fun s : Option ℝ × ℤ × ℤ => s.1 = none ∧ 1859 < s.2.2 ∧ s.2.2 ≤ 200001 ∧ s.2.1 = yearStart s.2.2 ∧
        yearStart (s.2.2 - 1) ≤ n ∧ n < s.2.1)
      (fun s : Option ℝ × ℤ × ℤ => (300000 - s.2.2).toNat) ?_ ?_ ?_
    · exact ⟨rfl, le_refl _, by simp [yearStart_0], Or.inr rfl⟩
    · simp [Rs.loopFuel]
    · rintro - ⟨r, it, yr⟩ ⟨a0, a1, a2, a3⟩
      simp only at a0 a1 a2 a3
      subst a0
      by_cases hc : n ≥ it
      · have hyr : yr < 200001 := by
          by_contra hbig
          have := yearStart_mono (a := 200001) (b := yr) (by norm_num) (by omega)
          omega
        right
        refine ⟨(none, it + days_in_year (α := ℝ) yr, yr + 1), ?_, ⟨rfl, by simp only; omega, ?_, Or.inl ⟨by simp only; omega, ?_⟩⟩, by simp only; omega⟩
        · simp only [hc, not_true, if_false, if_neg (by omega : ¬ (yr ≥ 300000)), id_pure]
        · simp only [yearStart_succ yr a1, a2]
        · simp only [add_sub_cancel_right]; rw [← a2]; exact hc
      · left
        refine ⟨(none, it, yr), by simp only [hc, not_false_eq_true, if_true, id_pure], ?_⟩
        rcases a3 with ⟨a3, a4⟩ | a3
        · refine ⟨rfl, a3, ?_, a2, a4, by simp only; omega⟩
          by_contra hbig
          simp only at hbig
          have := yearStart_mono (a := 200001) (b := yr - 1) (by norm_num) (by omega)
          omega
        · exfalso; subst a3; rw [a2, yearStart_0] at hc; omega
  obtain ⟨r, it, yr⟩ := s
  obtain ⟨k0, k1, k1', k2, k3, k4⟩ := key
  simp only at k0 k1 k1' k2 k3 k4
  subst k0
  obtain ⟨y, rfl⟩ : ∃ y, yr = y + 1 := ⟨yr - 1, by ring⟩
  have e := yearStart_succ y (by omega)
  rw [add_sub_cancel_right] at k3
  have hit : it - days_in_year (α := ℝ) y = yearStart y := by rw [k2, e]; simp [diy]
  simp only [add_sub_cancel_right, hit, id_run, id_pure]
  have key2 : ∀ s : ℤ × ℤ, forIn (m := Id) [0:Rs.loopFuel] (yearStart y, 1) (fun _ s =>
        if ¬ s.1 + days_in_month (α := ℝ) y s.2 ≤ n then ForInStep.done (s.1, s.2)
        else ForInStep.yield (s.1 + days_in_month (α := ℝ) y s.2, s.2 + 1)) = s →
      1 ≤ s.2 ∧ s.2 ≤ 12 ∧ s.1 = yearStart y + monthStart y s.2 ∧ s.1 ≤ n ∧ n < s.1 + dim y s.2 := by
    intro s hs
    rw [← hs]
    refine while_inv Rs.loopFuel _ _
      (fun s : ℤ × ℤ => 1 ≤ s.2 ∧ s.2 ≤ 12 ∧ s.1 = yearStart y + monthStart y s.2 ∧ s.1 ≤ n)
      (fun s : ℤ × ℤ => 1 ≤ s.2 ∧ s.2 ≤ 12 ∧ s.1 = yearStart y + monthStart y s.2 ∧ s.1 ≤ n ∧ n < s.1 + dim y s.2)
      (fun s : ℤ × ℤ => (13 - s.2).toNat) ?_ ?_ ?_
    · exact ⟨le_refl _, by norm_num, by simp [monthStart_1], k3⟩
    · simp [Rs.loopFuel]
    · rintro - ⟨a, m⟩ ⟨a1, a2, a3, a4⟩
      simp only at a1 a2 a3 a4
      by_cases hc : a + days_in_month (α := ℝ) y m ≤ n
      · right
        have em := monthStart_succ y m a1
        refine ⟨(a + days_in_month (α := ℝ) y m, m + 1), by simp [hc], ⟨by simp only; omega, ?_, ?_, hc⟩, by simp only; omega⟩
        · by_contra hbig
          simp only at hbig
          have : m = 12 := by omega
          subst this
          have e13 := monthStart_13 y
          norm_num at em
          have : dim y 12 = days_in_month (α := ℝ) y 12 := rfl
          omega
        · simp only [em, a3]; simp only [dim]; ring
      · left
        exact ⟨(a, m), by simp [hc], a1, a2, a3, a4, not_le.mp hc⟩
  generalize hs' : (forIn (m := Id) [0:Rs.loopFuel] _ _ : Id (ℤ × ℤ)) = s'
  obtain ⟨b1, b2, b3, b4, b5⟩ := key2 s' hs'
  refine ⟨y, s'.2, n - s'.1 + 1, by omega, by omega, b1, b2, by omega, by omega, by push_cast; ring, by omega⟩

/-- `+t_in=mjd +t_out=yyyymmdd` and back gives the day again, from 1859-01-01 to the year 200000. -/
theorem mjd_round_trip_yyyymmdd (n : ℤ) (h1 : 45 ≤ n) (h2 : n < yearStart 200001) :
    yyyymmdd_to_mjd (mjd_to_yyyymmdd (n : ℝ)) = n := by
  obtain ⟨y, m, d, a1, a2, a3, a4, a5, a6, a7, a8⟩ := mjd_to_yyyymmdd_spec n h1 h2
  rw [a7, yyyymmdd_to_mjd_eq y m d a1 a2 a3 a4 a5 a6, ← a8]

/-- Two dates of the calendar never give the same day, and the date comes back from its day. -/
theorem yyyymmdd_round_trip (y m d : ℤ) (hy : 1859 ≤ y) (hy2 : y ≤ 200000) (h1 : 1 ≤ m) (h2 : m ≤ 12) (h3 : 1 ≤ d)
    (h4 : d ≤ days_in_month (α := ℝ) y m) :
    mjd_to_yyyymmdd (yyyymmdd_to_mjd ((y : ℝ) * 10000 + m * 100 + d)) = (y : ℝ) * 10000 + m * 100 + d := by
  have ms : ∀ a b : ℤ, 1 ≤ a → a ≤ b → ∀ y, monthStart y a ≤ monthStart y b := by
    intro a b ha hab y
    induction b, hab using Int.leInduction with
    | base => rfl
    | succ b hb ih => rw [monthStart_succ y b (by omega)]; have := dim_range y b; omega
  have ylt : ∀ y m d : ℤ, 1859 ≤ y → 1 ≤ m → m ≤ 12 → 1 ≤ d → d ≤ dim y m →
      yearStart y ≤ yearStart y + monthStart y m + d - 1 ∧ yearStart y + monthStart y m + d - 1 < yearStart (y + 1) := by
    intro y m d a1 a2 a3 a4 a5
    have e1 := ms 1 m (le_refl _) a2 y
    have e2 := ms (m + 1) 13 (by omega) (by omega) y
    rw [monthStart_1] at e1
    rw [monthStart_13, monthStart_succ y m a2] at e2
    rw [yearStart_succ y a1]
    omega
  rw [yyyymmdd_to_mjd_eq y m d hy hy2 h1 h2 h3 h4]
  obtain ⟨b1, b2⟩ := ylt y m d hy h1 h2 h3 h4
  have l := yearStart_lb y hy
  have u := yearStart_mono (a := y + 1) (b := 200001) (by omega) (by omega)
  obtain ⟨y', m', d', a1, a2, a3, a4, a5, a6, a7, a8⟩ := mjd_to_yyyymmdd_spec _ (by omega) (lt_of_lt_of_le b2 u)
  rw [a7]
  obtain ⟨c1, c2⟩ := ylt y' m' d' a1 a3 a4 a5 a6
  have ey : y' = y := by
    refine yearStart_inj (x := ((yearStart y + monthStart y m + d - 1 : ℤ) : ℝ)) a1 hy ?_ ?_ ?_ ?_ <;>
      first
        | exact Int.cast_le.mpr (by omega)
        | exact Int.cast_lt.mpr (by omega)
  subst ey
  have em : m' = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := ms (m' + 1) m (by omega) (by omega) y'
      rw [monthStart_succ y' m' a3] at this
      omega
    · have := ms (m + 1) m' (by omega) (by omega) y'
      rw [monthStart_succ y' m h1] at this
      have : dim y' m = days_in_month (α := ℝ) y' m := rfl
      omega
  subst em
  have : d' = d := by omega
  rw [this]

/-- The days of 1858 are the ones `yyyymmdd_to_mjd` misses: MJD 0 is 1858-11-17, the code (and PROJ 9.9.1)
answers 365. -/
theorem yyyymmdd_to_mjd_1858 : yyyymmdd_to_mjd (18581117 : ℝ) = 365 := by
  unfold yyyymmdd_to_mjd
  simp only [num_isFinite, not_true, if_false, num_ofScientific, num_div, num_mul, num_sub, num_ofInt, num_add,
    lits.2.2.2, show (100.0 : ℝ) = 100 by norm_num, id_bind]
  rw [floor_i32_int _ 1858 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [floor_i32_int _ 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [floor_i32_int _ 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hdim : dim 1858 11 = 30 := by simp [dim, days_in_month, clamped_month]
  rw [if_neg (by simp), daynumber_eq 1858 11 17 (by norm_num) (by norm_num) (by norm_num) (by rw [hdim]; norm_num)]
  have hm : monthStart 1858 11 = 304 := by
    rw [show (11 : ℤ) = 1+1+1+1+1+1+1+1+1+1+1 by norm_num]
    iterate 10 rw [monthStart_succ _ _ (by norm_num)]
    rw [monthStart_1]
    simp [dim, days_in_month, clamped_month, is_leap_year]
  rw [hm]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : s = (none, ((304 + 17 : ℤ) : ℝ), 1857, 0) := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _ (fun s : Option ℝ × ℝ × ℤ × ℤ => s = (none, ((304 + 17 : ℤ) : ℝ), 1857, 0))
      (fun s : Option ℝ × ℝ × ℤ × ℤ => s = (none, ((304 + 17 : ℤ) : ℝ), 1857, 0)) (fun _ => 0) ?_ ?_ ?_
    · norm_num
    · simp [Rs.loopFuel]
    · rintro - s rfl
      left
      exact ⟨_, by simp; rfl, by norm_num⟩
  subst key
  simp only [id_run, id_pure]
  norm_num

/-! ## `unitconvert` -/

/-- Without a time unit, a point goes and comes back, whatever the units: the factors the parser accepts are
never zero. Radians out bring in `+vunits`, `+z_0` and `+lon_wrap`, radians in bring in `+lon_0`, `+pm` and `+geoc`, on one way only
as in PROJ: the frame must then be the neutral one. -/
theorem UnitConvert.round_trip (self : UnitConvert ℝ) (c q : Gen.engine.Coord ℝ) (hxy : self.xy_factor ≠ 0)
    (hz : self.z_factor ≠ 0) (ti : self.t_in = none) (tu : self.t_out = none)
    (hr : self.right = .Radians → self.vfr_meter = 1 ∧ self.z0 = 0 ∧ self.lon_wrap = none)
    (hl : self.left = .Radians → self.geoc = false ∧ self.from_greenwich + self.lam0 = 0 ∧ (self.over = true ∨ |c.x| < Real.pi))
    (hq : self.forward c = .ok q) : self.inverse q = .ok c := by
  obtain ⟨x, y, z, t⟩ := c
  have e1 (a : ℝ) : a * self.xy_factor * (1 / self.xy_factor) = a := by field_simp
  have e2 (a : ℝ) : a * self.z_factor * (1 / self.z_factor) = a := by field_simp
  have hf : self.forward ⟨x, y, z, t⟩ = .ok ⟨x * self.xy_factor, y * self.xy_factor, z * self.z_factor, t⟩ := by
    unfold forward convert convert_time
    simp only [ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure]
    split_ifs with h
    · simp only [(hr h).1, (hr h).2.1, (hr h).2.2, engine.wrap_longitude, add_zero, one_mul, id_run, id_pure]
    · rfl
  rw [hf] at hq
  cases hq
  unfold inverse convert convert_time_inverse
  simp only [ti, tu, num_mul, num_add, num_div, id_run, id_pure, num_ofScientific, one_lit, e1, e2]
  by_cases h : self.left = .Radians
  · obtain ⟨g, l0, h3⟩ := hl h
    simp only [h, g, l0, add_zero, if_true, Bool.false_eq_true, if_false]
    by_cases h2 : self.over = true
    · simp only [h2, not_true, if_false]; rfl
    · simp only [h2, not_false_eq_true, if_true]
      show Except.ok _ = _
      simp only [angle.adjlon_of_lt x (h3.resolve_left h2)]
  · simp only [h, if_false]; rfl

/-- The affine form the planner merges is the step itself, both ways. -/
theorem UnitConvert.affine_eq (self : UnitConvert ℝ) (c : Gen.engine.Coord ℝ) (a : Gen.engine.plan.Affine ℝ) (inv : Bool)
    (h : self.affine inv = some a) :
    (if inv then self.inverse c else self.forward c) = .ok (a.apply c) := by
  unfold affine at h
  simp only [num_eq, id_run, id_pure, num_div, num_ofScientific] at h
  split_ifs at h with h1 h2 h3 h4
  · cases h
    simp only [not_or, Option.isSome_iff_ne_none, ne_eq, not_not] at h1
    subst h2
    unfold inverse convert convert_time_inverse
    simp only [h1.1, h1.2, h3, if_true, if_false, num_mul, num_div, num_ofScientific]
    simp [Gen.engine.plan.Affine.scale, Gen.engine.plan.Affine.new, Gen.engine.plan.Affine.apply, one_lit]
    rfl
  · cases h
    simp only [not_or, Option.isSome_iff_ne_none, ne_eq, not_not] at h1
    have h2' : inv = false := by simpa using h2
    subst h2'
    unfold forward convert convert_time
    simp only [h1.1, h1.2, num_mul, num_add]
    by_cases h5 : self.right = Horizontal.Radians
    · simp only [h5, true_and, not_or, not_not, Option.isSome_iff_ne_none, ne_eq] at h4
      have this : self.vfr_meter * (c.z * self.z_factor + self.z0) = c.z * self.z_factor := by
        rw [h4.1.1, h4.1.2]; norm_num
      have w : ∀ l : ℝ, engine.wrap_longitude self.lon_wrap l = l := by
        intro l; rw [h4.2]; rfl
      simp [w, Gen.engine.plan.Affine.scale, Gen.engine.plan.Affine.new, Gen.engine.plan.Affine.apply, one_lit, h5, this]
      rfl
    · simp [Gen.engine.plan.Affine.scale, Gen.engine.plan.Affine.new, Gen.engine.plan.Affine.apply, one_lit, h5]
      rfl

/-- So a plan may merge `unitconvert`: see `plan_correct`. -/
theorem UnitConvert.affine_faithful (self : UnitConvert ℝ) : Gen.engine.plan.Faithful self.toStep := by
  intro inv a h
  refine ⟨?_, fun c => self.affine_eq c a inv h⟩
  change self.affine inv = some a at h
  unfold affine at h
  simp only [id_run, id_pure] at h
  split_ifs at h <;> cases h <;> exact Gen.engine.plan.Affine.scale_good _ _

/-- Every named unit has a positive factor. -/
theorem named_units_pos : ∀ u ∈ named_units (α := ℝ), 0 < u.factor := by
  intro u hu
  simp only [named_units, DEG_TO_RAD, GRAD_TO_RAD, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp only [num_div] <;> norm_num

/-- No unit `unitconvert` accepts has a zero factor: the round trip never divides by zero. -/
theorem resolve_unit_ne_zero (text key : String) (r : Resolved ℝ) (h : resolve_unit text key = .ok r) : r.factor ≠ 0 := by
  unfold resolve_unit at h
  simp only [bind, Except.bind, pure, Except.pure, num_eq, num_ofScientific, zero_lit] at h
  split at h
  · rename_i u hu
    cases h
    exact ne_of_gt (named_units_pos u (Array.mem_of_find?_eq_some hu))
  · split at h
    · split_ifs at h with h0
      cases h
      push Not at h0
      exact h0.1
    · cases h

/-! ## `push`, `pop`, `set`, `noop` -/

/-- `push` then `pop` of the same axes: the pushed components come back, the others are kept, and the stack
is the one there was before. -/
theorem push_pop (α : Type) [Num α] (a0 a1 a2 a3 : Bool) (c d : Gen.engine.Coord α) (s0 s1 s2 s3 : Array α) :
    let axes := #[a0, a1, a2, a3]
    let pushed := apply_stack axes c ⟨#[s0, s1, s2, s3]⟩ .Push
    pushed.1 = c ∧ apply_stack axes d pushed.2 .Pop =
      (⟨if a0 then c.x else d.x, if a1 then c.y else d.y, if a2 then c.z else d.z, if a3 then c.t else d.t⟩,
        ⟨#[s0, s1, s2, s3]⟩) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    simp [apply_stack, Gen.engine.PipelineStack.push_axis, Gen.engine.PipelineStack.pop_axis, Rs.setIdx, id_bind]

/-- `pop` on an empty stack changes nothing. -/
theorem pop_empty (α : Type) [Num α] (a0 a1 a2 a3 : Bool) (c : Gen.engine.Coord α) :
    apply_stack #[a0, a1, a2, a3] c Gen.engine.PipelineStack.new .Pop = (c, Gen.engine.PipelineStack.new) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    simp [apply_stack, Gen.engine.PipelineStack.new, Gen.engine.PipelineStack.pop_axis, Rs.setIdx, id_bind]

/-- `push` run backward is `pop` run forward, and the other way round. -/
theorem push_inverse_is_pop (α : Type) [Num α] (axes : Array Bool) (c : Gen.engine.Coord α) (s : Gen.engine.PipelineStack α) :
    (PushPop.mk axes .Push).inverse_in_pipeline c s = (PushPop.mk axes .Pop).forward_in_pipeline c s ∧
      (PushPop.mk axes .Pop).inverse_in_pipeline c s = (PushPop.mk axes .Push).forward_in_pipeline c s := ⟨rfl, rfl⟩

theorem Set.idempotent (α : Type) [Num α] (s : Set α) (c : Gen.engine.Coord α) : s.apply (s.apply c) = s.apply c := by
  simp only [Set.apply]
  congr 1 <;> cases Rs.idx s.values _ <;> rfl

theorem Noop.identity (α : Type) [Num α] (n : Noop) (c : Gen.engine.Coord α) : n.forward c = .ok c ∧ n.inverse c = .ok c :=
  ⟨rfl, rfl⟩

end ProjModel.Gen.projections.conversions
