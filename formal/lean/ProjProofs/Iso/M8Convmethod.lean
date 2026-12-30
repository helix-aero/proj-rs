import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.convmethod.s00
import ProjModel.Gen.iso19111.convmethod.s01
import ProjModel.Gen.iso19111.convmethod.s04
import ProjModel.Gen.iso19111.crs_ops.s00
import ProjModel.Gen.iso19111.crs_ops.s01
import ProjModel.Gen.iso19111.crs_ops.s02
import ProjModel.Gen.iso19111.crs_ops.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s06
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.model.s11
import ProjModel.Gen.iso19111.model.s12
import ProjModel.Gen.iso19111.model.s13
import ProjModel.Gen.iso19111.model.s16
import ProjModel.Gen.iso19111.model.s17
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.iso19111.model.s20
import ProjModel.Gen.iso19111.model.s21
import ProjModel.Gen.iso19111.convmethod.s03
import ProjModel.Gen.iso19111.crs_ops.s05

/-! # Small functions of the change of projection method, and units -/

namespace ProjModel.M8Convmethod

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

open Gen.iso19111.convmethod

theorem one_lit : (@OfScientific.ofScientific ℝ NNRatCast.toOfScientific 10 true 1) = 1 := by norm_num

/-- Degrees to radians and back is the identity over the reals. -/
theorem m8_deg_rad (x : ℝ) : rad_to_deg (deg_to_rad x) = x ∧ deg_to_rad (rad_to_deg x) = x
    ∧ deg_to_rad x = x * Real.pi / 180 := by
  have p := Real.pi_ne_zero
  have a (y : ℝ) : deg_to_rad y = y * Real.pi / 180 := by
    change y / (180.0 : ℝ) * Real.pi = _; norm_num; ring
  have b (y : ℝ) : rad_to_deg y = y * 180 / Real.pi := by
    change y / Real.pi * (180.0 : ℝ) = _; norm_num; ring
  refine ⟨?_, ?_, a x⟩
  · rw [a, b]; field_simp
  · rw [a, b]; field_simp

/-- An angle is stored in degrees and a length in metres: the values in SI units are the radians and the metres. -/
theorem m8_angle_length (x : ℝ) :
    angle_value x = .Measure ⟨x, .degree⟩ ∧ length_value x = .Measure ⟨x, .metre⟩
      ∧ Measure.si_value (⟨x, .degree⟩ : Measure ℝ) = deg_to_rad x ∧ Measure.si_value (⟨x, .metre⟩ : Measure ℝ) = x := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change x * (Real.pi / (180.0 : ℝ)) = x / (180.0 : ℝ) * Real.pi
    generalize (180.0 : ℝ) = c
    ring
  · change x * (OfScientific.ofScientific 10 true 1 : ℝ) = x
    exact (congrArg (x * ·) one_lit).trans (mul_one x)

/-- A parameter that the conversion does not have is zero, in the unit asked for; one that it has is given as it is stored. -/
theorem m8_measure (c : Conversion α) (k : ℤ) (u : UnitOfMeasure α) :
    (c.measure_of_code k = none → convmethod.measure c k u = ⟨0.0, u⟩ ∧ si c k = 0.0)
      ∧ (∀ m, c.measure_of_code k = some m → convmethod.measure c k u = m ∧ si c k = m.si_value) := by
  refine ⟨fun h => ?_, fun m h => ?_⟩
  · unfold convmethod.measure si Conversion.numeric_si; rw [h]; exact ⟨rfl, rfl⟩
  · unfold convmethod.measure si Conversion.numeric_si; rw [h]; exact ⟨rfl, rfl⟩

/-- The function whose zeros are the two standard parallels: it is zero exactly when the constant `K` is the one of a cone
that keeps the scale at the latitude of sine `x`. -/
theorem m8_lcc_zero (x k e n : ℝ)
    (h : ((1 - x) / (1 + x) * ((1 + e * x) / (1 - e * x)) ^ e) ^ n ≠ 0) :
    lcc_1sp_to_2sp_f x k e n = 0 ↔
      k * k = (1 - x * x) / (1 - e * x * (e * x)) / ((1 - x) / (1 + x) * ((1 + e * x) / (1 - e * x)) ^ e) ^ n := by
  have e1 : lcc_1sp_to_2sp_f x k e n = (1 - x * x) / (1 - e * x * (e * x))
      - k * k * ((1 - x) / (1 + x) * ((1 + e * x) / (1 - e * x)) ^ e) ^ n := by
    change ((1.0 : ℝ) - x * x) / ((1.0 : ℝ) - e * x * (e * x))
      - k * k * (((1.0 : ℝ) - x) / ((1.0 : ℝ) + x) * (((1.0 : ℝ) + e * x) / ((1.0 : ℝ) - e * x)) ^ e) ^ n = _
    rw [show (1.0 : ℝ) = 1 by norm_num]
  rw [e1, sub_eq_zero, eq_div_iff h, eq_comm]

/-- At the pole the function is zero, and it does not depend on the sign of `K`. -/
theorem m8_lcc_pole (k e n : ℝ) (h : n ≠ 0) :
    lcc_1sp_to_2sp_f 1 k e n = 0 ∧ ∀ x, lcc_1sp_to_2sp_f x (-k) e n = lcc_1sp_to_2sp_f x k e n := by
  constructor
  · change ((1.0 : ℝ) - 1 * 1) / ((1.0 : ℝ) - e * 1 * (e * 1))
      - k * k * (((1.0 : ℝ) - 1) / ((1.0 : ℝ) + 1) * (((1.0 : ℝ) + e * 1) / ((1.0 : ℝ) - e * 1)) ^ e) ^ n = 0
    rw [show (1.0 : ℝ) = 1 by norm_num]
    simp [Real.zero_rpow h]
  · intro x
    unfold lcc_1sp_to_2sp_f
    simp only [LotC.num_mul, neg_mul_neg]

/-! ## `crs_ops` -/

/-- Two units are the same when the names are equal and the factors within 1e-12: a reflexive and symmetric relation. -/
theorem m8_same_measure_unit (u v : UnitOfMeasure ℝ) :
    crs_ops.same_measure_unit u u = true ∧ crs_ops.same_measure_unit u v = crs_ops.same_measure_unit v u
      ∧ (crs_ops.same_measure_unit u v = true ↔ u.name = v.name ∧ |u.factor - v.factor| ≤ (1.0e-12 : ℝ)) := by
  have key (a b : UnitOfMeasure ℝ) : crs_ops.same_measure_unit a b = true ↔ a.name = b.name ∧ |a.factor - b.factor| ≤ (1.0e-12 : ℝ) := by
    unfold crs_ops.same_measure_unit
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact Iff.rfl
  refine ⟨(key u u).2 ⟨rfl, by norm_num⟩, ?_, key u v⟩
  rw [Bool.eq_iff_iff, key, key, abs_sub_comm, eq_comm]

/-- A conversion and a concatenation never carry TOWGS84 parameters. -/
theorem m8_operation_has_towgs84 (o : CoordinateOperation α) (h : crs_ops.operation_has_towgs84 o = true) :
    ∃ t, o = .Transformation t ∧ t.towgs84_lenient.isSome = true := by
  cases o with
  | Transformation t => exact ⟨t, rfl, h⟩
  | _ => cases h

/-- The WGS 84 of the registry: the name of the datum or the name of the ensemble, exactly. -/
theorem m8_named_wgs84 (c : Crs α) :
    crs_ops.named_wgs84 c = true ↔
      (∃ d, (crs_ops.geodetic_anchor c).1 = some d ∧ d.name = "World Geodetic System 1984")
        ∨ ∃ e, (crs_ops.geodetic_anchor c).2 = some e ∧ e.name = "World Geodetic System 1984 ensemble" := by
  unfold crs_ops.named_wgs84
  generalize crs_ops.geodetic_anchor c = p
  obtain ⟨d, e⟩ := p
  cases d <;> cases e <;> simp

/-- `is_equivalent_to_with_source` only adds to `is_equivalent_to_with`: what is equivalent stays so, and nothing is added for the
strict criterion or for a method code that is not a number. -/
theorem m8_equivalent_with_source (a b : Conversion α) (g : GeodeticCRS α) (c : equiv.Equivalence) :
    (a.is_equivalent_to_with b c = true → a.is_equivalent_to_with_source b g c = true)
      ∧ a.is_equivalent_to_with_source b g .Strict = a.is_equivalent_to_with b .Strict
      ∧ (convmethod.method_code a = none → a.is_equivalent_to_with_source b g c = a.is_equivalent_to_with b c) := by
  unfold Conversion.is_equivalent_to_with_source
  generalize Conversion.is_equivalent_to_with_source.deep (α := α) Rs.loopFuel = r
  unfold Conversion.is_equivalent_to_with_source.once
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [ite_eq_left h]; rfl
  · cases h : a.is_equivalent_to_with b .Strict <;> rfl
  · intro k
    simp only [k]
    cases h : a.is_equivalent_to_with b c with
    | true => rfl
    | false => cases c <;> rfl

end ProjModel.M8Convmethod
