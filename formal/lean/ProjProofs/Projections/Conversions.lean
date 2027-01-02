import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjProofs.Core.UnitsCalendar
import ProjModel.Gen.projections.conversions.s02
import ProjProofs.Core.Plan

/-! # `conversions`: `unitconvert`, `push`, `pop`, `set`, `noop`, and the calendars -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ProjModel.Gen.projections.conversions

open LotC

/-! ## Calendars -/

theorem lits : (-1.0e8 : ℝ) = -100000000 ∧ (1.0e8 : ℝ) = 100000000 ∧ (-10000.0 : ℝ) = -10000 ∧ (10000.0 : ℝ) = 10000 := by
  norm_num

noncomputable abbrev diy (y : ℤ) : ℤ := days_in_year (α := ℝ) y
noncomputable abbrev dim (y m : ℤ) : ℤ := days_in_month (α := ℝ) y m

theorem diy_pos (y : ℤ) : 365 ≤ diy y ∧ diy y ≤ 366 := by
  unfold diy days_in_year; split_ifs <;> omega

theorem dim_range (y m : ℤ) : 28 ≤ dim y m ∧ dim y m ≤ 31 := by
  unfold dim days_in_month
  simp only
  split <;> (try split_ifs) <;> (try split) <;> omega

/-- The twelve months add up to the days of the year. -/
theorem monthStart_13 (y : ℤ) : monthStart y 13 = diy y := by
  rw [show (13 : ℤ) = 1+1+1+1+1+1+1+1+1+1+1+1+1 by norm_num]
  iterate 12 rw [monthStart_succ _ _ (by norm_num)]
  rw [monthStart_1]
  simp only [days_in_month, clamped_month, diy, days_in_year]
  norm_num
  split_ifs <;> norm_num

theorem floor_i32_int (x : ℝ) (n : ℤ) (h1 : (n : ℝ) ≤ x) (h2 : x < n + 1) (h3 : -(2 ^ 31) ≤ n) (h4 : n ≤ 2 ^ 31 - 1) :
    floor_i32 x = n := by
  have hf : ⌊x⌋ = n := by rw [Int.floor_eq_iff]; exact ⟨h1, h2⟩
  unfold floor_i32
  simp only [num_floor, num_isFinite, num_ofInt, num_lt, num_gt, id_run, id_pure, ite_true, not_true, false_or, hf]
  have e1 : (((-(2 ^ 31) : ℤ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h3
  have e2 : (n : ℝ) ≤ ((2 ^ 31 - 1 : ℤ) : ℝ) := by exact_mod_cast h4
  rw [ite_eq_right (by push Not; exact ⟨e1, e2⟩)]
  exact satInt_int _ _ _ h3 h4

/-- The first day of a year. -/
noncomputable def yearStart (y : ℤ) : ℤ := dayOf y 1 1

theorem yearStart_bound (y : ℤ) (h1 : -300000 ≤ y) (h2 : y ≤ 300000) : -110500000 ≤ yearStart y ∧ yearStart y ≤ 109500000 := by
  simp only [yearStart, dayOf]; norm_num; omega

theorem civil_first (y : ℤ) (l : -1000000 ≤ y) (u : y ≤ 1000000) : civil_to_mjd (α := ℝ) y 1 1 = (yearStart y : ℝ) :=
  civil_eq y 1 1 le_rfl (by norm_num) le_rfl (by have := (dim_range y 1).1; simp only [dim] at this; omega) l u

theorem yearStart_succ (y : ℤ) : yearStart (y + 1) = yearStart y + diy y := dayOf_year y

theorem yearStart_mono {a b : ℤ} (h : a ≤ b) : yearStart a ≤ yearStart b := by
  induction b, h using Int.leInduction with
  | base => rfl
  | succ y h ih => rw [yearStart_succ y]; have := diy_pos y; omega

theorem yearStart_inj {a b : ℤ} {x : ℝ} (h1 : (yearStart a : ℝ) ≤ x) (h2 : x < yearStart (a + 1))
    (h3 : (yearStart b : ℝ) ≤ x) (h4 : x < yearStart (b + 1)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (yearStart (a + 1) : ℝ) ≤ yearStart b := by exact_mod_cast yearStart_mono (by omega)
    linarith
  · have : (yearStart (b + 1) : ℝ) ≤ yearStart a := by exact_mod_cast yearStart_mono (by omega)
    linarith

/-- A date is in its year. -/
theorem in_year (y m d : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 12) (h3 : 1 ≤ d) (h4 : d ≤ dim y m) :
    yearStart y ≤ dayOf y m d ∧ dayOf y m d < yearStart (y + 1) := by
  have mono : ∀ a b : ℤ, 1 ≤ a → a ≤ b → monthStart y a ≤ monthStart y b := by
    intro a b ha hab
    induction b, hab using Int.leInduction with
    | base => rfl
    | succ b hb ih => rw [monthStart_succ y b (by omega)]; have := (dim_range y b).1; simp only [dim] at this; omega
  have e1 := mono 1 m le_rfl h1
  have e2 := mono (m + 1) 13 (by omega) (by omega)
  rw [monthStart_1] at e1
  rw [monthStart_13, monthStart_succ y m h1] at e2
  rw [yearStart_succ, dayOf_month y m d h1 h2]
  simp only [dim] at h4
  unfold yearStart
  omega

/-- `decimalyear_to_mjd` in the years -10000 to 10000: the start of the year, and the fraction of its days. -/
theorem decimalyear_to_mjd_eq (d : ℝ) (h1 : -10000 ≤ d) (h2 : d ≤ 10000) :
    decimalyear_to_mjd d = some (yearStart ⌊d⌋ + (d - ⌊d⌋) * diy ⌊d⌋) := by
  have hy : (-10000 : ℤ) ≤ ⌊d⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have hy2 : ⌊d⌋ ≤ 10000 := by have := Int.floor_mono h2; simpa using this
  have hfl : floor_i32 d = ⌊d⌋ := floor_i32_int d _ (Int.floor_le d) (Int.lt_floor_add_one d) (by omega) (by omega)
  unfold decimalyear_to_mjd
  simp only [num_ge, num_le, num_ofScientific, lits.2.2.1, lits.2.2.2, hfl]
  rw [ite_eq_right (by simp; constructor <;> linarith)]
  simp only [num_ofInt, num_add, num_mul, num_sub, id_run, id_pure, civil_first _ (show -1000000 ≤ ⌊d⌋ by omega) (by omega)]

/-- `mjd_to_decimalyear` up to a hundred million days on either side: the year the day is in, and its fraction. -/
theorem mjd_to_decimalyear_spec (mjd : ℝ) (h1 : -100000000 ≤ mjd) (h2 : mjd ≤ 100000000) :
    ∃ y : ℤ, (yearStart y : ℝ) ≤ mjd ∧ mjd < yearStart (y + 1) ∧
      mjd_to_decimalyear mjd = some (y + (mjd - yearStart y) / diy y) := by
  have n1 : (-100000000 : ℤ) ≤ ⌊mjd⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have n2 : ⌊mjd⌋ ≤ 100000000 := by have := Int.floor_mono h2; simpa using this
  obtain ⟨y, m, d, hc, y1, y2, m1, m2, d1, d2, hn⟩ := day_of_civil ⌊mjd⌋ (by omega) (by omega)
  have hfl : floor_i32 mjd = ⌊mjd⌋ := floor_i32_int _ _ (Int.floor_le _) (Int.lt_floor_add_one _) (by omega) (by omega)
  obtain ⟨b1, b2⟩ := in_year y m d m1 m2 d1 d2
  refine ⟨y, ?_, ?_, ?_⟩
  · exact (Int.cast_le.mpr (by omega : yearStart y ≤ ⌊mjd⌋)).trans (Int.floor_le _)
  · exact Int.floor_lt.mp (by omega)
  · unfold mjd_to_decimalyear
    simp only [num_ge, num_le, num_ofScientific, lits.1, lits.2.1, num_isFinite, hfl, hc]
    rw [ite_eq_right (by simp; constructor <;> linarith)]
    simp only [num_ofInt, num_add, num_mul, num_sub, num_div, id_run, id_pure, civil_first y y1 y2]

/-- Decimal year to MJD and back, for every year the code takes. -/
theorem decimalyear_round_trip (d : ℝ) (h1 : -10000 ≤ d) (h2 : d ≤ 10000) :
    (decimalyear_to_mjd d).bind mjd_to_decimalyear = some d := by
  have hy : (-10000 : ℤ) ≤ ⌊d⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have hy2 : ⌊d⌋ ≤ 10000 := by have := Int.floor_mono h2; simpa using this
  rw [decimalyear_to_mjd_eq d h1 h2, Option.bind_some]
  have f0 := Int.floor_le d
  have f1 := Int.lt_floor_add_one d
  set y := ⌊d⌋
  have hd1 : (365 : ℝ) ≤ diy y := by exact_mod_cast (diy_pos y).1
  have hd2 : (diy y : ℝ) ≤ 366 := by exact_mod_cast (diy_pos y).2
  have b : -5000000 ≤ yearStart y ∧ yearStart y ≤ 5000000 := by simp only [yearStart, dayOf]; norm_num; omega
  have l' : (-5000000 : ℝ) ≤ yearStart y := by exact_mod_cast b.1
  have u' : (yearStart y : ℝ) ≤ 5000000 := by exact_mod_cast b.2
  have e1 : (d - y) * diy y < diy y := by nlinarith
  have e0 : 0 ≤ (d - y) * diy y := by nlinarith
  obtain ⟨z, z1, z2, z3⟩ := mjd_to_decimalyear_spec (yearStart y + (d - y) * diy y) (by linarith) (by linarith)
  have : z = y := yearStart_inj z1 z2 (by linarith) (by rw [yearStart_succ y]; push_cast; linarith)
  subst this
  rw [z3]
  congr 1
  field_simp
  ring

/-- MJD to decimal year and back, in the years -10000 to 10000. -/
theorem mjd_round_trip_decimalyear (mjd : ℝ) (h1 : yearStart (-10000) ≤ mjd) (h2 : mjd < yearStart 10000) :
    (mjd_to_decimalyear mjd).bind decimalyear_to_mjd = some mjd := by
  have b1 := (yearStart_bound (-10000) (by norm_num) (by norm_num)).1
  have b2 : yearStart 10000 ≤ 100000000 := by simp only [yearStart, dayOf]; norm_num
  have b1 : -100000000 ≤ yearStart (-10000) := by simp only [yearStart, dayOf]; norm_num
  have b1' : (-100000000 : ℝ) ≤ yearStart (-10000) := by exact_mod_cast b1
  have b2' : (yearStart 10000 : ℝ) ≤ 100000000 := by exact_mod_cast b2
  obtain ⟨y, z1, z2, z3⟩ := mjd_to_decimalyear_spec mjd (by linarith) (by linarith)
  have hd1 : (365 : ℝ) ≤ diy y := by exact_mod_cast (diy_pos y).1
  have hylt : y < 10000 := by
    by_contra hc
    have : (yearStart 10000 : ℝ) ≤ yearStart y := by exact_mod_cast yearStart_mono (by omega)
    linarith
  have hyge : -10000 ≤ y := by
    by_contra hc
    have : (yearStart (y + 1) : ℝ) ≤ yearStart (-10000) := by exact_mod_cast yearStart_mono (by omega)
    linarith
  rw [yearStart_succ y] at z2
  push_cast at z2
  have r0 : 0 ≤ (mjd - yearStart y) / diy y := div_nonneg (by linarith) (by linarith)
  have r1 : (mjd - yearStart y) / diy y < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hyR : (-10000 : ℝ) ≤ y := by exact_mod_cast hyge
  have hyR2 : (y : ℝ) + 1 ≤ 10000 := by exact_mod_cast hylt
  have hf : ⌊(y : ℝ) + (mjd - yearStart y) / diy y⌋ = y := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [z3, Option.bind_some, decimalyear_to_mjd_eq _ (by linarith) (by linarith), hf]
  congr 1
  field_simp
  ring

/-- The day of a date `yyyymmdd` of the calendar. -/
theorem yyyymmdd_to_mjd_eq (y m d : ℤ) (hy : -10000 ≤ y) (hy2 : y ≤ 200000) (h1 : 1 ≤ m) (h2 : m ≤ 12) (h3 : 1 ≤ d)
    (h4 : d ≤ dim y m) : yyyymmdd_to_mjd ((y : ℝ) * 10000 + m * 100 + d) = some (dayOf y m d : ℝ) := by
  have hd := (dim_range y m).2
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have m2 : (m : ℝ) ≤ 12 := by exact_mod_cast h2
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast h3
  have d2 : (d : ℝ) ≤ 31 := by exact_mod_cast (by omega : d ≤ 31)
  have y1 : (-10000 : ℝ) ≤ y := by exact_mod_cast hy
  have y2 : (y : ℝ) ≤ 200000 := by exact_mod_cast hy2
  unfold yyyymmdd_to_mjd
  rw [ite_eq_right (by simp only [num_ofScientific, num_le, num_lt]; norm_num; constructor <;> linarith)]
  simp only [num_ofScientific, num_div, num_mul, num_sub, num_ofInt, num_add,
    lits.2.2.2, show (100.0 : ℝ) = 100 by norm_num, id_run, id_pure]
  rw [floor_i32_int (((y : ℝ) * 10000 + m * 100 + d) / 10000) y (by rw [le_div_iff₀ (by norm_num)]; linarith)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith) (by omega) (by omega)]
  rw [floor_i32_int (((y : ℝ) * 10000 + m * 100 + d - y * 10000) / 100) m (by rw [le_div_iff₀ (by norm_num)]; linarith)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith) (by omega) (by omega)]
  rw [floor_i32_int ((y : ℝ) * 10000 + m * 100 + d - y * 10000 - m * 100) d (by linarith) (by linarith) (by omega) (by omega)]
  rw [civil_eq y m d h1 h2 h3 h4 (by omega) (by omega)]

/-- The date of a moment is the date of the day it is in: a moment never takes the date of the day after. -/
theorem mjd_to_yyyymmdd_spec (mjd : ℝ) (h1 : -100000000 ≤ mjd) (h2 : mjd ≤ 100000000) :
    ∃ y m d : ℤ, 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ dim y m ∧
      mjd_to_yyyymmdd mjd = some ((y : ℝ) * 10000 + m * 100 + d) ∧ ⌊mjd⌋ = dayOf y m d := by
  have n1 : (-100000000 : ℤ) ≤ ⌊mjd⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have n2 : ⌊mjd⌋ ≤ 100000000 := by have := Int.floor_mono h2; simpa using this
  obtain ⟨y, m, d, hc, y1, y2, m1, m2, d1, d2, hn⟩ := day_of_civil ⌊mjd⌋ (by omega) (by omega)
  have hfl : floor_i32 mjd = ⌊mjd⌋ := floor_i32_int _ _ (Int.floor_le _) (Int.lt_floor_add_one _) (by omega) (by omega)
  refine ⟨y, m, d, m1, m2, d1, d2, ?_, hn⟩
  unfold mjd_to_yyyymmdd
  simp only [num_ge, num_le, num_ofScientific, lits.1, lits.2.1, num_isFinite, hfl, hc]
  rw [ite_eq_right (by simp; constructor <;> linarith)]
  simp only [num_ofInt, num_add, num_mul, lits.2.2.2, show (100.0 : ℝ) = 100 by norm_num, id_run, id_pure]

/-- A date comes back from its day, whatever the hour. -/
theorem yyyymmdd_round_trip (y m d : ℤ) (hour : ℝ) (hy : -10000 ≤ y) (hy2 : y ≤ 200000) (h1 : 1 ≤ m) (h2 : m ≤ 12)
    (h3 : 1 ≤ d) (h4 : d ≤ days_in_month (α := ℝ) y m) (t0 : 0 ≤ hour) (t1 : hour < 1) :
    (yyyymmdd_to_mjd ((y : ℝ) * 10000 + m * 100 + d)).bind (fun day => mjd_to_yyyymmdd (day + hour)) =
      some ((y : ℝ) * 10000 + m * 100 + d) := by
  rw [yyyymmdd_to_mjd_eq y m d hy hy2 h1 h2 h3 h4, Option.bind_some]
  have b := in_year y m d h1 h2 h3 h4
  have b1 := yearStart_bound y (by omega) (by omega)
  have b2 : yearStart y ≤ 80000000 := by simp only [yearStart, dayOf]; norm_num; omega
  have b3 : -5000000 ≤ yearStart y := by simp only [yearStart, dayOf]; norm_num; omega
  have b4 := yearStart_succ y
  have b5 := diy_pos y
  have c1 : (-5000000 : ℝ) ≤ dayOf y m d := by exact_mod_cast (by omega : -5000000 ≤ dayOf y m d)
  have c2 : (dayOf y m d : ℝ) ≤ 80000366 := by exact_mod_cast (by omega : dayOf y m d ≤ 80000366)
  have hfl : ⌊(dayOf y m d : ℝ) + hour⌋ = dayOf y m d := by rw [Int.floor_eq_iff]; constructor <;> linarith
  have hfl' : floor_i32 ((dayOf y m d : ℝ) + hour) = dayOf y m d :=
    floor_i32_int _ _ (by linarith) (by linarith) (by omega) (by omega)
  unfold mjd_to_yyyymmdd
  simp only [num_ge, num_le, num_ofScientific, lits.1, lits.2.1, num_isFinite, hfl',
    civil_of_day y m d h1 h2 h3 h4 (by omega) (by omega)]
  rw [ite_eq_right (by simp; constructor <;> linarith)]
  simp only [num_ofInt, num_add, num_mul, lits.2.2.2, show (100.0 : ℝ) = 100 by norm_num, id_run, id_pure]

/-- The origin of the count: MJD 0 is 1858-11-17. PROJ 9.9.1 answers 365, and is wrong for every date before 1859. -/
theorem yyyymmdd_to_mjd_origin : yyyymmdd_to_mjd (18581117 : ℝ) = some 0 := by
  have h := yyyymmdd_to_mjd_eq 1858 11 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [dim, days_in_month, clamped_month])
  rw [show dayOf 1858 11 17 = 0 by simp [dayOf]] at h
  norm_num at h
  exact h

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
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure]
    split_ifs with h
    · simp only [(hr h).1, (hr h).2.1, (hr h).2.2, engine.wrap_longitude, add_zero, one_mul, id_run, id_pure]
    · rfl
  rw [hf] at hq
  cases hq
  unfold inverse convert convert_time_inverse convert_time
  simp only [num_isFinite, bind, Except.bind, pure, Except.pure, not_true_eq_false, if_false, ti, tu, num_mul, num_add, num_div, id_run, id_pure, num_ofScientific, one_lit, e1, e2]
  by_cases h : self.left = .Radians
  · obtain ⟨g, l0, h3⟩ := hl h
    simp only [h, g, l0, add_zero, if_true, Bool.false_eq_true, if_false]
    by_cases h2 : self.over = true
    · simp only [h2, not_true, if_false]
    · simp only [h2, not_false_eq_true, if_true]
      show Except.ok _ = _
      simp only [angle.adjlon_of_lt x (h3.resolve_left h2)]
  · simp only [h, if_false]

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
    unfold inverse convert convert_time_inverse convert_time
    simp only [num_isFinite, bind, Except.bind, pure, Except.pure, not_true_eq_false, if_false, h1.1, h1.2, h3, if_true, if_false, num_mul, num_div, num_ofScientific]
    simp [Gen.engine.plan.Affine.scale, Gen.engine.plan.Affine.new, Gen.engine.plan.Affine.apply, one_lit]
  · cases h
    simp only [not_or, Option.isSome_iff_ne_none, ne_eq, not_not] at h1
    have h2' : inv = false := by simpa using h2
    subst h2'
    unfold forward convert convert_time
    simp only [num_isFinite, bind, Except.bind, pure, Except.pure, not_true_eq_false, if_false, h1.1, h1.2, num_mul, num_add]
    by_cases h5 : self.right = Horizontal.Radians
    · simp only [h5, true_and, not_or, not_not, Option.isSome_iff_ne_none, ne_eq] at h4
      have this : self.vfr_meter * (c.z * self.z_factor + self.z0) = c.z * self.z_factor := by
        rw [h4.1.1, h4.1.2]; norm_num
      have w : ∀ l : ℝ, engine.wrap_longitude self.lon_wrap l = l := by
        intro l; rw [h4.2]; rfl
      simp [w, Gen.engine.plan.Affine.scale, Gen.engine.plan.Affine.new, Gen.engine.plan.Affine.apply, one_lit, h5, this]
    · simp [Gen.engine.plan.Affine.scale, Gen.engine.plan.Affine.new, Gen.engine.plan.Affine.apply, one_lit, h5]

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
