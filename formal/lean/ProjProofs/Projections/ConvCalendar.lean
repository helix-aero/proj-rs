import ProjProofs.Projections.Conversions

/-! # `conversions`: decimal years and MJD before 1859, where no leap day is counted -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.conversions

open LotC

/-- Below MJD 45 (1859-01-01) `mjd_to_decimalyear` is a straight line of 365 days a year. -/
theorem ConvK2.mjd_to_decimalyear_before_1859 (mjd : ℝ) (h1 : -100000000 ≤ mjd) (h2 : mjd < 45) :
    mjd_to_decimalyear mjd = 1859 + (mjd - 45) / 365 := by
  unfold mjd_to_decimalyear
  simp only [num_ge, num_le, num_ofScientific, lits.1, lits.2.1, num_isFinite]
  rw [if_neg (by simp; constructor <;> linarith)]
  simp only [num_ofInt, num_add, num_mul, num_sub, num_div, id_bind]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : s = (none, 1859, ((14 + 31 : ℤ) : ℝ)) := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _
      (fun s : Option ℝ × ℤ × ℝ => s = (none, 1859, ((14 + 31 : ℤ) : ℝ)))
      (fun s : Option ℝ × ℤ × ℝ => s = (none, 1859, ((14 + 31 : ℤ) : ℝ)))
      (fun _ => 0) rfl (by simp [Rs.loopFuel]) ?_
    rintro - s rfl
    left
    have hc : ¬ (((14 + 31 : ℤ) : ℝ) ≤ mjd) := by push_cast; linarith
    refine ⟨(none, 1859, ((14 + 31 : ℤ) : ℝ)), ?_, rfl⟩
    simp only [hc, not_false_eq_true, if_true, id_pure]
  subst key
  have d : days_in_year (α := ℝ) 1858 = 365 := by
    simp [days_in_year, is_leap_year]
  simp only [id_run, id_pure, show (1859 : ℤ) - 1 = 1858 by norm_num, d]
  push_cast
  ring

/-- Before 1859 `decimalyear_to_mjd` counts 365 days for every whole year, with no leap day, and the fraction with
the true length of the year. -/
theorem ConvK2.decimalyear_to_mjd_before_1859 (d : ℝ) (h1 : -10000 ≤ d) (h2 : d < 1859) :
    decimalyear_to_mjd d = 45 + 365 * ((⌊d⌋ : ℝ) - 1859) + (d - ⌊d⌋) * diy ⌊d⌋ := by
  have hy : ⌊d⌋ ≤ 1858 := by
    have : ⌊d⌋ < 1859 := Int.floor_lt.mpr (by exact_mod_cast h2)
    omega
  have hy0 : (-10000 : ℤ) ≤ ⌊d⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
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
    (fun s : ℤ × ℝ => s = (y - 1, ((y - 1859 : ℤ) : ℝ) * 365.0 + 14.0 + 31.0 + (d - y) * diy y))
    (fun s : ℤ × ℝ => s.2 = _) (fun _ => 0) ?_ (by simp [Rs.loopFuel]) ?_
  · rfl
  · rintro - s rfl
    left
    have hc : ¬ (y - 1 > 1858) := by omega
    refine ⟨(y - 1, ((y - 1859 : ℤ) : ℝ) * 365.0 + 14.0 + 31.0 + (d - y) * diy y), ?_, ?_⟩
    · simp only [hc, not_false_eq_true, if_true, id_pure]
    · push_cast; norm_num; ring

/-- Before 1859, a decimal year goes to MJD and back unchanged exactly when its year has 365 days or it is the first
of January: in a leap year the fraction comes back multiplied by 366/365. -/
theorem ConvK2.decimalyear_round_trip_before_1859_iff (d : ℝ) (h1 : -10000 ≤ d) (h2 : d < 1859) :
    mjd_to_decimalyear (decimalyear_to_mjd d) = d ↔ diy ⌊d⌋ = 365 ∨ d = ⌊d⌋ := by
  have hy : ⌊d⌋ ≤ 1858 := by
    have : ⌊d⌋ < 1859 := Int.floor_lt.mpr (by exact_mod_cast h2)
    omega
  have hy0 : (-10000 : ℤ) ≤ ⌊d⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have f0 := Int.floor_le d
  have f1 := Int.lt_floor_add_one d
  rw [ConvK2.decimalyear_to_mjd_before_1859 d h1 h2]
  set y := ⌊d⌋ with hydef
  have hd := diy_pos y
  have hd1 : (365 : ℝ) ≤ diy y := by exact_mod_cast hd.1
  have hd2 : (diy y : ℝ) ≤ 366 := by exact_mod_cast hd.2
  have hyR : (y : ℝ) ≤ 1858 := by exact_mod_cast hy
  have hyR0 : (-10000 : ℝ) ≤ y := by exact_mod_cast hy0
  have e0 : 0 ≤ (d - y) * diy y := mul_nonneg (by linarith) (by linarith)
  have e1 : (d - y) * diy y ≤ diy y := by nlinarith
  have lt45 : 45 + 365 * ((y : ℝ) - 1859) + (d - y) * diy y < 45 := by
    rcases eq_or_lt_of_le hy with h | h
    · have l : diy y = 365 := by rw [h]; simp [diy, days_in_year, is_leap_year]
      have lr : (diy y : ℝ) = 365 := by exact_mod_cast l
      have hyv : (y : ℝ) = 1858 := by exact_mod_cast h
      rw [lr, hyv]; rw [hyv] at f1; linarith
    · have : (y : ℝ) ≤ 1857 := by exact_mod_cast (by omega : y ≤ 1857)
      linarith
  rw [ConvK2.mjd_to_decimalyear_before_1859 _ (by linarith) lt45]
  have key : 1859 + (45 + 365 * ((y : ℝ) - 1859) + (d - y) * diy y - 45) / 365 - d
      = (d - y) * ((diy y : ℝ) - 365) / 365 := by ring
  rw [← sub_eq_zero, key, div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by exact_mod_cast (by linarith : (diy y : ℝ) = 365))
    · norm_num at h
  · rintro (h | h)
    · have : (diy y : ℝ) = 365 := by exact_mod_cast h
      exact Or.inl (Or.inr (by linarith))
    · exact Or.inl (Or.inl (by linarith))

end ProjModel.Gen.projections.conversions
