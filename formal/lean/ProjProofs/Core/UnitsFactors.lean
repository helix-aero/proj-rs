import ProjProofs.LemmasC
import ProjModel.Gen.projections.conversions.s02

/-! # The factor `unitconvert` multiplies by, the refused pairs, and the guards of the date conversions -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.conversions

open LotC

/-- What `+xy_in`, `+xy_out`, `+z_in`, `+z_out` give: the input unit over the output unit, 1 when absent, and the
angle kind of each side taken from the horizontal units. -/
theorem UnitConvert.create_factors (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (u : UnitConvert ℝ)
    (h : UnitConvert.create p f = .ok u) (o1 o2 o4 o5 : Option (Resolved ℝ)) (h1 : take_scale p "xy_in" = .ok o1)
    (h2 : take_scale p "xy_out" = .ok o2) (h4 : take_scale p "z_in" = .ok o4) (h5 : take_scale p "z_out" = .ok o5) :
    u.xy_factor = o1.elim 1 (·.factor) / o2.elim 1 (·.factor) ∧
      u.z_factor = o4.elim 1 (·.factor) / o5.elim 1 (·.factor) ∧
      u.left = o1.elim .Whatever (·.horizontal) ∧ u.right = o2.elim .Whatever (·.horizontal) := by
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold UnitConvert.create at h
  cases h7 : parse_time (α := ℝ) p "t_in" with
  | error e =>
    cases o1 <;> cases o2 <;> cases o4 <;> cases o5 <;>
      simp only [h1, h2, h4, h5, h7, bind, Except.bind, pure, Except.pure] at h <;>
      (repeat' split at h) <;> cases h
  | ok t7 =>
  cases h8 : parse_time (α := ℝ) p "t_out" with
  | error e =>
    cases o1 <;> cases o2 <;> cases o4 <;> cases o5 <;>
      simp only [h1, h2, h4, h5, h7, h8, bind, Except.bind, pure, Except.pure] at h <;>
      (repeat' split at h) <;> cases h
  | ok t8 =>
  cases o1 <;> cases o2 <;> cases o4 <;> cases o5 <;>
    simp only [h1, h2, h4, h5, h7, h8, bind, Except.bind, pure, Except.pure] at h <;>
    (repeat' split at h) <;>
    (first
      | (cases h; done)
      | (try cases h
         simp [Option.elim, one]))

/-- A linear unit on one side and an angular one on the other is an error. -/
theorem UnitConvert.create_mixed_refused (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (r1 r2 : Resolved ℝ)
    (a b : Bool) (h1 : take_scale p "xy_in" = .ok (some r1)) (h2 : take_scale p "xy_out" = .ok (some r2))
    (ha : r1.linear = some a) (hb : r2.linear = some b) (ne : a ≠ b) : ∃ e, UnitConvert.create p f = .error e := by
  unfold UnitConvert.create
  simp [h1, h2, ha, hb, same_family, ne, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A decimal year has no day exactly outside `±10000`, and a day no decimal year exactly outside a hundred million days. -/
theorem decimalyear_guards (x : ℝ) :
    (decimalyear_to_mjd x = none ↔ 10000 < |x|) ∧ (mjd_to_decimalyear x = none ↔ 100000000 < |x|) := by
  have a : (-10000.0 : ℝ) = -10000 := by norm_num
  have b : (10000.0 : ℝ) = 10000 := by norm_num
  have c : (-1.0e8 : ℝ) = -100000000 := by norm_num
  have d : (1.0e8 : ℝ) = 100000000 := by norm_num
  constructor
  · rw [← not_le, abs_le]
    unfold decimalyear_to_mjd
    simp only [num_ofScientific, a, b, Bool.and_eq_true, decide_eq_true_eq, num_le, id_run, id_pure]
    split_ifs with h <;> simp [h]
  · rw [← not_le, abs_le]
    unfold mjd_to_decimalyear
    simp only [num_ofScientific, c, d, Bool.and_eq_true, decide_eq_true_eq, num_le, id_run, id_pure]
    split_ifs with h <;> simp [h]

/-- A day has no date exactly outside a hundred million days on either side. -/
theorem mjd_to_yyyymmdd_far (x : ℝ) : mjd_to_yyyymmdd x = none ↔ 100000000 < |x| := by
  have c : (-1.0e8 : ℝ) = -100000000 := by norm_num
  have d : (1.0e8 : ℝ) = 100000000 := by norm_num
  rw [← not_le, abs_le]
  unfold mjd_to_yyyymmdd
  simp only [num_ofScientific, c, d, Bool.and_eq_true, decide_eq_true_eq, num_le, id_run, id_pure]
  split_ifs with h <;> simp [h]

/-- A number `yyyymmdd` is no date exactly when its year, the floor of its ten-thousandth, is outside -10000 to 1000000. -/
theorem yyyymmdd_to_mjd_far (x : ℝ) : yyyymmdd_to_mjd x = none ↔ ⌊x / 10000⌋ < -10000 ∨ 1000000 < ⌊x / 10000⌋ := by
  have c : (-1.0e8 : ℝ) = -100000000 := by norm_num
  have d : (1.000001e10 : ℝ) = 10000010000 := by norm_num
  have e : (⌊x / 10000⌋ < -10000 ∨ 1000000 < ⌊x / 10000⌋) ↔ ¬ (-100000000 ≤ x ∧ x < 10000010000) := by
    rw [Int.floor_lt, show (1000000 : ℤ) < ⌊x / 10000⌋ ↔ 1000001 ≤ ⌊x / 10000⌋ from Iff.rfl, Int.le_floor, div_lt_iff₀ (by norm_num),
      le_div_iff₀ (by norm_num)]
    push_cast
    constructor
    · rintro (h | h) ⟨l, r⟩ <;> linarith
    · intro h
      by_contra n
      push Not at n
      exact h ⟨by linarith [n.1], by linarith [n.2]⟩
  rw [e]
  unfold yyyymmdd_to_mjd
  simp only [num_ofScientific, c, d, Bool.and_eq_true, decide_eq_true_eq, num_le, num_lt, id_run, id_pure]
  split_ifs with h <;> simp [h]

theorem linear_proj_unit_none_iff (x : ℝ) :
    linear_proj_unit x = none ↔ ∀ u ∈ named_units (α := ℝ), u.linear = true → ¬ |u.factor - x| < 1.0e-10 * |x| := by
  unfold linear_proj_unit
  rw [Array.findSome?_eq_none_iff]
  refine forall₂_congr (fun u hu => ?_)
  simp

theorem angular_proj_unit_none_iff (x : ℝ) :
    angular_proj_unit x = none ↔ ∀ u ∈ named_units (α := ℝ), u.linear = false → ¬ |u.factor - x| < 1.0e-10 * |x| := by
  unfold angular_proj_unit
  rw [Array.findSome?_eq_none_iff]
  refine forall₂_congr (fun u hu => ?_)
  simp

end ProjModel.Gen.projections.conversions
