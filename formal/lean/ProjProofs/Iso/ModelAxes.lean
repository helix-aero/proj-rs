import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.normalize.s04

/-! # Which of the coordinate systems that the constructors build get their axes reversed for display -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.normalize

open LotC Gen.iso19111.model

theorem ninety : (Measure.angle (90.0 : ℝ)).convert_to UnitOfMeasure.degree = 90 ∧
    (Measure.angle (180.0 : ℝ)).convert_to UnitOfMeasure.degree = 180 ∧
    (Measure.angle (0.0 : ℝ)).convert_to UnitOfMeasure.degree = 0 := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have a : (90.0 : ℝ) = 90 := by norm_num
  have b : (180.0 : ℝ) = 180 := by norm_num
  have p : Real.pi / 180 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  have c : ∀ v : ℝ, (Measure.angle v).convert_to UnitOfMeasure.degree = v := by
    intro v
    unfold Measure.angle Measure.convert_to UnitOfMeasure.degree
    simp only [id_run, id_pure, num_eq, num_pi, num_div, num_ofScientific, z, b, p, if_false, Measure.si_value, num_mul]
    exact mul_div_cancel_right₀ v p
  exact ⟨by rw [c, a], by rw [c, b], by rw [c, z]⟩

/-- Latitude then longitude is reversed for display, longitude then latitude is not, in any unit. -/
theorem geographic_orders (u : UnitOfMeasure ℝ) :
    axes_are_switched (EllipsoidalCS.create_latitude_longitude u).axes = true ∧
      axes_are_switched (EllipsoidalCS.create_longitude_latitude u).axes = false := by
  constructor <;> rfl

/-- Northing then easting is reversed; easting then northing and westing then southing are left. -/
theorem projected_orders (u : UnitOfMeasure ℝ) :
    axes_are_switched (CartesianCS.create_northing_easting u).axes = true ∧
      axes_are_switched (CartesianCS.create_easting_northing u).axes = false ∧
      axes_are_switched (CartesianCS.create_westing_southing u).axes = false := by
  refine ⟨rfl, rfl, rfl⟩

/-- The two polar systems that list the easting first are left as they are. -/
theorem polar_orders (u : UnitOfMeasure ℝ) :
    axes_are_switched (CartesianCS.create_north_pole_easting_south_northing_south u).axes = false ∧
      axes_are_switched (CartesianCS.create_south_pole_easting_north_northing_north u).axes = false := by
  obtain ⟨a, b, c⟩ := ninety
  have far : ¬ |(90:ℝ) - 180| < 1.0e-10 ∧ ¬ |(90:ℝ) - 0| < 1.0e-10 ∧ ¬ |(90:ℝ) - -90| < 1.0e-10 := by
    norm_num
  constructor <;>
  · unfold axes_are_switched
    simp [CartesianCS.create_north_pole_easting_south_northing_south, CartesianCS.create_south_pole_easting_north_northing_north,
      Rs.idx, Axis.with_meridian, Axis.new, Meridian.create, Axis.direction', Axis.meridian', Meridian.longitude', a, b, c]
    norm_num [abs_of_nonneg, abs_of_neg]

end ProjModel.Gen.iso19111.normalize
