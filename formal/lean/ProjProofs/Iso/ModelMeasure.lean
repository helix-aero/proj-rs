import ProjProofs.LemmasC
import ProjProofs.Iso.Equiv
import ProjModel.Gen.iso19111.convmethod.s04

/-! # `iso19111::model` measures and the small steps of `convmethod` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model

open LotC

/-- Converting to a unit and back gives the value again; units with a null factor are left out. -/
theorem convert_round_trip (m : Measure ℝ) (u : UnitOfMeasure ℝ) (hm : m.unit.factor ≠ 0) (hu : u.factor ≠ 0) :
    (Measure.new (m.convert_to u) u).convert_to m.unit = m.value := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold Measure.new Measure.convert_to
  simp only [id_run, id_pure, num_eq, z, hm, hu, if_false, Measure.si_value, num_mul, num_div]
  field_simp

/-- A target unit with factor zero leaves the number as it is: no division by zero. -/
theorem convert_to_null_unit (m : Measure ℝ) (u : UnitOfMeasure ℝ) (hu : u.factor = 0) : m.convert_to u = m.value := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold Measure.convert_to
  simp only [id_run, id_pure, num_eq, z, hu, if_true]

/-- 100 grads are 90 degrees. -/
theorem grad_to_degree (v : ℝ) : (Measure.new v UnitOfMeasure.grad).convert_to UnitOfMeasure.degree = v * (9 / 10) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have a : (180.0 : ℝ) = 180 := by norm_num
  have b : (200.0 : ℝ) = 200 := by norm_num
  have p : Real.pi / 180 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  unfold Measure.new Measure.convert_to UnitOfMeasure.grad UnitOfMeasure.degree
  simp only [id_run, id_pure, num_eq, num_pi, num_div, num_ofScientific, z, a, b, p, if_false, Measure.si_value, num_mul]
  field_simp
  ring

/-- Under `Equivalent`, the unit a measure is written in does not matter. -/
theorem measure_equivalent_any_unit (m : Measure ℝ) (u : UnitOfMeasure ℝ) (hu : u.factor ≠ 0) :
    Gen.iso19111.equiv.measure_equivalent m (Measure.new (m.convert_to u) u) .Equivalent = true := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have e : (Measure.new (m.convert_to u) u).si_value = m.si_value := by
    unfold Measure.new Measure.convert_to
    simp only [id_run, id_pure, num_eq, z, hu, if_false, Measure.si_value, num_mul, num_div]
    field_simp
  unfold Gen.iso19111.equiv.measure_equivalent
  rw [if_neg (by decide), e]
  exact Gen.iso19111.equiv.close_si_refl _ _ (by norm_num)

/-- Under `Strict` it does: the same length written in another unit is refused. -/
theorem measure_strict_needs_unit (m : Measure ℝ) (u : UnitOfMeasure ℝ) (n : m.unit.name ≠ u.name) (v : ℝ) :
    Gen.iso19111.equiv.measure_equivalent m (Measure.new v u) .Strict = false := by
  simp [Gen.iso19111.equiv.measure_equivalent, Measure.beq, UnitOfMeasure.eq, Measure.new, n]

end ProjModel.Gen.iso19111.model

namespace ProjModel.Gen.iso19111.convmethod

open LotC Gen.iso19111.model

theorem zero_literal : (0.0 : ℝ) = 0 := by norm_num

/-- Converting to the method a conversion already has gives it back unchanged, on any base. -/
theorem convert_to_own_method (b : GeodeticCRS ℝ) (c : Conversion ℝ) (t : ℤ) (h : method_code c = some t) :
    convert_to_other_method b c t = some c := by
  simp [convert_to_other_method, h]

/-- The squared eccentricity of an inverse flattening of 0 (a sphere) is 0, and above 1 it is strictly between 0 and 1:
the range the Mercator and Lambert round trips ask for. -/
theorem squared_eccentricity_range (el : Ellipsoid ℝ) :
    (el.inverse_flattening' = 0 → Gen.iso19111.esri_parammap.squared_eccentricity el = 0) ∧
      (1 < el.inverse_flattening' → 0 < Gen.iso19111.esri_parammap.squared_eccentricity el ∧
        Gen.iso19111.esri_parammap.squared_eccentricity el < 1) := by
  have a : (1.0 : ℝ) = 1 := by norm_num
  have b : (2.0 : ℝ) = 2 := by norm_num
  unfold Gen.iso19111.esri_parammap.squared_eccentricity
  simp only [num_eq, num_div, num_mul, num_sub, num_ofScientific, a, b, zero_literal]
  generalize el.inverse_flattening' = f
  constructor
  · rintro rfl; simp
  · intro h
    have f0 : f ≠ 0 := by linarith
    simp only [f0, not_false_eq_true, if_true]
    have p : 0 < 1 / f := by positivity
    have q : 1 / f < 1 := (div_lt_one (by linarith)).mpr h
    constructor
    · exact mul_pos p (by linarith)
    · nlinarith [mul_pos (sub_pos.mpr q) (sub_pos.mpr q)]

/-- Rounding to a thousandth of a degree moves the value by less than `1e-11`. -/
theorem round_thousandth_close (d : ℝ) : |round_thousandth_if_close d - d| ≤ 1e-11 := by
  unfold round_thousandth_if_close
  simp only [num_sub, num_add, num_mul, num_div, num_abs, num_floor, num_lt, num_ofScientific]
  split_ifs with h
  · have e : (⌊d * 1000.0 + 0.5⌋ : ℝ) / 1000.0 - d = -(d * 1000.0 - ⌊d * 1000.0 + 0.5⌋) / 1000 := by
      rw [show (1000.0 : ℝ) = 1000 by norm_num]; ring
    rw [e, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1000), div_le_iff₀ (by norm_num)]
    exact h.le.trans (by norm_num)
  · rw [sub_self, abs_zero]; norm_num

/-- Standard parallels on either side of the equator at the same latitude make no cone: LCC 2SP to 1SP is refused. -/
theorem lcc_2sp_symmetric_refused (c : Conversion ℝ) (e2 a : ℝ) (sym : si c 8824 = -si c 8823)
    (far : 1e-10 ≤ |Real.log (Gen.projmath.tsfn (si c 8823) (Real.sin (si c 8823)) (√e2))
      - Real.log (Gen.projmath.tsfn (-si c 8823) (Real.sin (-si c 8823)) (√e2))|) :
    lcc_2sp_to_1sp c e2 a = none := by
  have m : Gen.projmath.msfn (Real.sin (-si c 8823)) (Real.cos (-si c 8823)) e2
      = Gen.projmath.msfn (Real.sin (si c 8823)) (Real.cos (si c 8823)) e2 := by
    simp [Gen.projmath.msfn, Real.sin_neg, Real.cos_neg]
  have l : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  unfold lcc_2sp_to_1sp
  simp only [id_run, id_pure, LATITUDE_1ST_STD_PARALLEL, LATITUDE_2ND_STD_PARALLEL, sym, num_sin, num_cos, num_sqrt, num_ln,
    num_sub, num_div, num_abs, num_lt, num_ofScientific, l, m, sub_self, zero_div, abs_zero, not_lt.mpr far, if_false]
  have z : (0:ℝ) < 1e-10 := by norm_num
  split_ifs <;> first | rfl | exact absurd z ‹_›

end ProjModel.Gen.iso19111.convmethod
