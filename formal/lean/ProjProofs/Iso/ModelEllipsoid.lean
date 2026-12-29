import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s04

/-! # `iso19111::model::Ellipsoid`: the second axis and the inverse flattening -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model.Ellipsoid

open LotC

theorem z0 : (0.0 : ℝ) = 0 := by norm_num
theorem o1 : (1.0 : ℝ) = 1 := by norm_num

/-- An ellipsoid from `a` and `1/f` reports that `1/f`, 0 meaning a sphere, and its second axis is `a (1 - f)`. -/
theorem flattened_sphere_spec (name : String) (a rf : ℝ) :
    (create_flattened_sphere name a rf).inverse_flattening' = rf ∧
      (create_flattened_sphere name a rf).computed_semi_minor_axis.value = (if rf = 0 then a else a * (1 - 1 / rf)) ∧
      (create_flattened_sphere name a rf).semi_major_axis.si_value = a := by
  unfold create_flattened_sphere create
  by_cases h : rf = 0 <;>
    simp [h, z0, o1, Ellipsoid.inverse_flattening', computed_semi_minor_axis, Measure.length, UnitOfMeasure.metre,
      Ellipsoid.semi_major_axis, Measure.si_value]

/-- An ellipsoid from its two axes reports `1/f = a / (a - b)`, or 0 when they are equal, and gives `b` back. -/
theorem two_axis_spec (name : String) (a b : ℝ) :
    (create_two_axis name a b).inverse_flattening' = (if a = b then 0 else a / (a - b)) ∧
      (create_two_axis name a b).computed_semi_minor_axis.value = b ∧
      (create_two_axis name a b).semi_major_axis.si_value = a := by
  unfold create_two_axis create
  by_cases h : a = b <;>
    simp [h, z0, o1, Ellipsoid.inverse_flattening', computed_semi_minor_axis, Measure.length, UnitOfMeasure.metre,
      Ellipsoid.semi_major_axis, Measure.si_value]

/-- From `1/f` to the second axis and back gives `1/f` again, for `a ≠ 0` and `1/f ≠ 0`. -/
theorem inverse_flattening_round_trip (name : String) (a rf : ℝ) (ha : a ≠ 0) (hr : rf ≠ 0) :
    (create_two_axis name a (create_flattened_sphere name a rf).computed_semi_minor_axis.value).inverse_flattening' = rf := by
  have h : a ≠ a * (1 - 1 / rf) := by
    intro e
    have : a * (1 / rf) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact ha h
    · exact hr (by simpa using h)
  rw [(flattened_sphere_spec name a rf).2.1, if_neg hr, (two_axis_spec _ _ _).1, if_neg h]
  field_simp
  ring

/-- From the second axis to `1/f` and back gives the second axis again, spheres included. -/
theorem semi_minor_round_trip (name : String) (a b : ℝ) (ha : a ≠ 0) :
    (create_flattened_sphere name a (create_two_axis name a b).inverse_flattening').computed_semi_minor_axis.value = b := by
  rw [(two_axis_spec name a b).1, (flattened_sphere_spec _ _ _).2.1]
  by_cases h : a = b
  · simp [h]
  · have d : a - b ≠ 0 := sub_ne_zero.mpr h
    rw [if_neg h, if_neg (div_ne_zero ha d)]
    field_simp
    ring

/-- Built from `1/f`, an ellipsoid is a sphere exactly when `1/f` is 0. -/
theorem flattened_sphere_is_sphere (name : String) (a rf : ℝ) : (create_flattened_sphere name a rf).is_sphere = true ↔ rf = 0 := by
  unfold create_flattened_sphere create
  by_cases h : rf = 0 <;> simp [h, z0, is_sphere]

/-- Built from two axes, it is a sphere when they differ by at most `1e-10` of the first. -/
theorem two_axis_is_sphere (name : String) (a b : ℝ) :
    (create_two_axis name a b).is_sphere = true ↔ |b - a| ≤ 1e-10 * |a| := by
  have l : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  unfold create_two_axis create
  simp only [is_sphere, id_run, id_pure, Measure.length, UnitOfMeasure.metre, Measure.si_value, decide_eq_true_eq, num_abs,
    num_sub, num_mul, num_le, num_ofScientific, o1, l, mul_one]

end ProjModel.Gen.iso19111.model.Ellipsoid

namespace ProjModel.Gen.iso19111.model.BoundingBox

open LotC

/-- `create` refuses a south bound north of the north bound, whatever the longitudes. -/
theorem create_refuses_inverted (w s e n : ℝ) (h : n < s) :
    create w s e n = .error (.Invalid "the south bound of a bounding box is north of its north bound") := by
  unfold create
  simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end ProjModel.Gen.iso19111.model.BoundingBox
