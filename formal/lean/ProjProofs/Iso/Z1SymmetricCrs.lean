import ProjProofs.Iso.Z1Symmetric
import ProjProofs.Iso.SameOptions
import ProjProofs.Iso.RcEquivCrs
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.buildop.s05

/-! # Vertical and engineering CRS, values of parameters: equality in both orders, in the three criteria -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

/-- Two coordinate systems by the directions and the units of their axes. -/
theorem z1_axes_direction_comm (l r : CoordinateSystem ℝ) : axes_direction_and_unit l r = axes_direction_and_unit r l := by
  unfold axes_direction_and_unit
  have := zip_all_comm (fun a b : Axis ℝ => decide (a.direction' = b.direction') &&
      close_si a.unit'.conversion_to_si b.unit'.conversion_to_si 1.0e-10)
    (fun a b => by rw [close_si_comm]; simp only [eq_comm]) l.axes.toList r.axes.toList
  dsimp only
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip]
  simp only [eq_comm (a := Int.ofNat l.axes.size), eq_comm (a := Int.ofNat (CoordinateSystem.ctorIdx l))]
  exact congrArg _ this

/-- Two ellipsoids by their two parameters. -/
theorem z1_ellipsoid_parameters_comm (a b : Ellipsoid ℝ) : ellipsoid_parameters_match a b = ellipsoid_parameters_match b a := by
  unfold ellipsoid_parameters_match
  dsimp only
  rw [close_si_comm (Measure.si_value (Ellipsoid.semi_major_axis a)), close_si_comm (Measure.si_value (Ellipsoid.semi_major_axis a)),
    close_si_comm (Ellipsoid.inverse_flattening' a)]
  simp only [or_comm (a := Ellipsoid.name a = _), num_abs, num_max, num_sub, abs_sub_comm (Ellipsoid.inverse_flattening' a),
    max_comm |Ellipsoid.inverse_flattening' a|]

private theorem round_neg (x : ℝ) : Num.round (-x) = -(Num.round x : ℝ) := by
  show ProjModel.Real'.round (-x) = -ProjModel.Real'.round x
  unfold ProjModel.Real'.round
  rcases lt_trichotomy x 0 with h | h | h
  · rw [if_pos (by linarith), if_neg (by linarith), show -x + 1 / 2 = -(x - 1 / 2) by ring, Int.floor_neg]; push_cast; ring
  · subst h; norm_num
  · rw [if_neg (by linarith), if_pos (by linarith), show -x - 1 / 2 = -(x + 1 / 2) by ring, Int.ceil_neg]; push_cast; ring

/-- Two values of a parameter of one kind, angles taken up to a turn. -/
theorem z1_values_comm (a b : Measure ℝ) (c : Equivalence) (h : a.unit'.kind' = b.unit'.kind') : buildop.measures_equivalent a b c = buildop.measures_equivalent b a c := by
  unfold buildop.measures_equivalent
  by_cases hc : c = .Strict
  · simp only [hc, if_true, id_run, id_pure, num_eq, eq_comm]
  rw [if_neg hc, if_neg hc, h]
  generalize a.si_value = x
  generalize b.si_value = y
  have turn : |y - x - Num.round ((y - x) / Rs.tau) * Rs.tau| = |x - y - Num.round ((x - y) / Rs.tau) * (Rs.tau : ℝ)| := by
    rw [show y - x = -(x - y) by ring, neg_div, round_neg, ← abs_neg]
    congr 1; ring
  simp only [num_isInfinite, Bool.false_eq_true, false_and, if_false, num_abs, num_max, num_sub, num_mul, num_div, id_run, id_pure, id_bind]
  simp only [turn, abs_sub_comm y x, max_comm |y| |x|]

/-- Two transformations to WGS 84 by their seven parameters. -/
theorem z1_helmert_comm (l r : Transformation ℝ) : buildop.helmert_parameters_match l r = buildop.helmert_parameters_match r l := by
  unfold buildop.helmert_parameters_match
  rcases l.towgs84_strict with _ | _ | a <;> rcases r.towgs84_strict with _ | _ | b <;> try rfl
  have := zip_all_comm (fun x y : ℝ => close_si x y 1.0e-10) (fun x y => close_si_comm x y _) a.toList b.toList
  simp only [id_run, id_pure]
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip]
  exact this

private theorem same_epoch_comm (a b : Option ℝ) : same_epoch a b = same_epoch b a := by
  unfold same_epoch
  cases a <;> cases b <;> simp [eq_comm]

private theorem vertical_anchor_comm (l r : VerticalCRS ℝ) : vertical_anchor l r = vertical_anchor r l := by
  unfold vertical_anchor
  cases l.datum' <;> cases r.datum' <;> cases l.datum_ensemble <;> cases r.datum_ensemble <;> dsimp only <;>
    first
      | rw [same_name_comm, same_epoch_comm, models_equivalent_comm]
      | exact same_name_comm _ _
      | rfl

/-- Two vertical CRS. -/
theorem z1_vertical_crs_comm (l r : VerticalCRS ℝ) (c : Equivalence) : l.is_equivalent_to_with r c = r.is_equivalent_to_with l c := by
  unfold VerticalCRS.is_equivalent_to_with
  rw [vertical_crs_strict_comm, equivalent_name_comm, vertical_anchor_comm, z1_axes_direction_comm]

/-- Two engineering CRS. -/
theorem z1_engineering_crs_comm (l r : EngineeringCRS ℝ) (c : Equivalence) : l.is_equivalent_to_with r c = r.is_equivalent_to_with l c := by
  unfold EngineeringCRS.is_equivalent_to_with EngineeringDatum.is_equivalent_to
  rw [same_name_comm l.name, same_name_comm l.datum'.name, engineering_datum_equivalent_comm, coordinate_system_equivalent_comm,
    z1_axes_direction_comm, Same.cartesian_xy_comm]

end ProjModel.Gen.iso19111.equiv
