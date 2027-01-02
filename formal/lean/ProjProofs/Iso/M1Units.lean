import ProjProofs.LemmasC
import ProjProofs.Iso.Equiv
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

/-! # `iso19111::model`: units, measures, and the built-in ellipsoids and meridians -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.model

open LotC

/-- A full turn in the three angular units is 2π; the radian is the SI unit. -/
theorem m1_turn : (Measure.new 360 (UnitOfMeasure.degree (α := ℝ))).si_value = 2 * Real.pi ∧
    (Measure.new 400 (UnitOfMeasure.grad (α := ℝ))).si_value = 2 * Real.pi ∧
    (Measure.new (2 * Real.pi) (UnitOfMeasure.radian (α := ℝ))).si_value = 2 * Real.pi := by
  have a : (180.0 : ℝ) = 180 := by norm_num
  have b : (200.0 : ℝ) = 200 := by norm_num
  have c : (1.0 : ℝ) = 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Measure.si_value, Measure.new, UnitOfMeasure.degree, UnitOfMeasure.grad, UnitOfMeasure.radian, num_mul, num_div, num_pi, a, b, c] <;> ring

/-- 10000 feet are 3048 metres, and a year is 365.25 days of 86400 seconds. -/
theorem m1_foot_year : (Measure.new 10000 (UnitOfMeasure.foot (α := ℝ))).convert_to_unit UnitOfMeasure.metre = 3048 ∧
    (UnitOfMeasure.year (α := ℝ)).conversion_to_si = 365.25 * 86400 := by
  constructor
  · unfold Measure.convert_to_unit Measure.convert_to
    simp only [id_run, id_pure]
    rw [if_neg (by show ¬ ((1.0 : ℝ) = 0.0); norm_num)]
    simp only [Measure.si_value, Measure.new, UnitOfMeasure.foot, UnitOfMeasure.metre, num_mul, num_div]
    norm_num
  · simp only [UnitOfMeasure.year, UnitOfMeasure.conversion_to_si]; norm_num

/-- The built-in measures: a length in metres and a scale are their own SI value, an angle is in degrees; each says the kind of its unit. -/
theorem m1_measures (v : ℝ) : (Measure.length v).si_value = v ∧ (Measure.scale v).si_value = v ∧
    (Measure.angle v).si_value = v * (Real.pi / 180) ∧ (Measure.length v).unit'.kind' = .Linear ∧ (Measure.scale v).unit'.kind' = .Scale ∧
    (Measure.angle v).unit'.kind' = .Angular := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
    simp only [Measure.si_value, Measure.length, Measure.scale, Measure.angle, UnitOfMeasure.metre, UnitOfMeasure.unity, UnitOfMeasure.degree, num_mul, num_div, num_pi] <;>
    norm_num

/-- `convert_to_unit` is `convert_to`, and a measure in its own unit keeps its value, a unit of factor zero included. -/
theorem m1_convert_own (m : Measure ℝ) (t : UnitOfMeasure ℝ) : m.convert_to_unit t = m.convert_to t ∧ m.convert_to_unit m.unit = m.value := by
  refine ⟨rfl, ?_⟩
  unfold Measure.convert_to_unit Measure.convert_to
  simp only [id_run, id_pure]
  by_cases h : m.unit.factor = 0
  · rw [if_pos (by show m.unit.factor = 0.0; rw [h]; norm_num)]
  · rw [if_neg (by show ¬ m.unit.factor = 0.0; rw [show (0.0 : ℝ) = 0 by norm_num]; exact h)]
    simp only [Measure.si_value, num_mul, num_div]
    field_simp

/-- Two units are equal when their names are, letter for letter, and their factors are within 1e-10 of the larger one; the kind is not looked at. The answer is
the same in both orders, and a unit is equal to itself. -/
theorem m1_unit_eq (a b : UnitOfMeasure ℝ) :
    (a.eq b = true ↔ a.name = b.name ∧ |a.factor - b.factor| ≤ 1e-10 * max |a.factor| |b.factor|) ∧ (a.same_name b = true ↔ a.name = b.name) ∧ a.eq b = b.eq a ∧
      a.eq a = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [UnitOfMeasure.eq, num_abs, num_sub, num_max, num_mul, num_le, Bool.and_eq_true, decide_eq_true_eq]
    rw [show (10e-11 : ℝ) = 1e-10 by norm_num]
  · simp [UnitOfMeasure.same_name]
  · simp only [UnitOfMeasure.eq, num_abs, num_sub, num_max, eq_comm (a := a.name), abs_sub_comm a.factor, max_comm |a.factor|]
  · simp [UnitOfMeasure.eq]; positivity

/-- An authority code is added to a unit without changing what it measures, nor what it is equal to. -/
theorem m1_unit_identifier (n s c : String) (f : ℝ) (k : UnitKind) :
    let u := (UnitOfMeasure.new n f k).with_identifier s c
    u.code_space' = s ∧ u.code' = c ∧ u.name' = n ∧ u.conversion_to_si = f ∧ u.kind' = k ∧ u.eq (UnitOfMeasure.new n f k) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact (m1_unit_eq _ _).1.mpr ⟨rfl, by simp [UnitOfMeasure.with_identifier]; positivity⟩

/-- The absent unit has no name and the factor one: it changes no value. -/
theorem m1_unit_none (v : ℝ) : (Measure.new v UnitOfMeasure.none').si_value = v ∧ (UnitOfMeasure.none' (α := ℝ)).kind = .None ∧
    (UnitOfMeasure.none' (α := ℝ)).eq UnitOfMeasure.unity = false := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [Measure.si_value, Measure.new, UnitOfMeasure.none', num_mul]; norm_num
  · simp [UnitOfMeasure.eq, UnitOfMeasure.none', UnitOfMeasure.unity]

/-- Two vertical extents are equal when their bounds and the name, kind and factor of their units are. -/
theorem m1_vertical_extent_eq (a b : VerticalExtent ℝ) : a.eq b = true ↔ a.minimum' = b.minimum' ∧ a.maximum' = b.maximum' ∧
    a.unit'.name = b.unit'.name ∧ a.unit'.kind = b.unit'.kind ∧ a.unit'.factor = b.unit'.factor := by
  unfold VerticalExtent.eq
  simp only [Bool.and_eq_true, decide_eq_true_eq, num_eq, and_assoc]
  rfl

/-- That equality is an equivalence relation. -/
theorem m1_vertical_extent_equivalence : _root_.Equivalence (fun a b : VerticalExtent ℝ => a.eq b = true) := by
  refine ⟨fun a => ?_, fun h => ?_, fun h k => ?_⟩ <;> rw [m1_vertical_extent_eq] at *
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩
  · exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.1.trans k.2.2.1, h.2.2.2.1.trans k.2.2.2.1, h.2.2.2.2.trans k.2.2.2.2⟩

/-- The values of a parameter that are numbers are measures in metres, degrees or no unit; a truth value, a number of a list, a file and a
text are kept apart. -/
theorem m1_parameter_values (v : ℝ) (u : UnitOfMeasure ℝ) (n : ℤ) (s : String) :
    ParameterValue.measure v u = .Measure (Measure.new v u) ∧ ParameterValue.length v = .measure v UnitOfMeasure.metre ∧
    ParameterValue.angle v = .measure v UnitOfMeasure.degree ∧ ParameterValue.scale v = .measure v UnitOfMeasure.unity ∧
    (ParameterValue.integer n : ParameterValue ℝ) = .Integer n ∧ (ParameterValue.boolean_true : ParameterValue ℝ) ≠ .boolean_false ∧
    (ParameterValue.filename s : ParameterValue ℝ) ≠ .string s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> intro h <;> cases h

/-! ## Ellipsoids and meridians -/

/-- An ellipsoid of null inverse flattening is a sphere; the other shapes are kept as they were given, never both. -/
theorem m1_ellipsoid_create (n b : String) (a c : Measure ℝ) (rf : ℝ) (h : rf ≠ 0) :
    Ellipsoid.create n a (.InverseFlattening 0) b = Ellipsoid.create n a .Sphere b ∧
    (Ellipsoid.create n a .Sphere b).inverse_flattening' = 0 ∧
    (Ellipsoid.create n a (.InverseFlattening rf) b).declared_inverse_flattening = some rf ∧
    (Ellipsoid.create n a (.InverseFlattening rf) b).semi_minor_axis = none ∧
    (Ellipsoid.create n a (.SemiMinorAxis c) b).declared_inverse_flattening = none ∧
    (Ellipsoid.create n a (.SemiMinorAxis c) b).semi_minor_axis = some c ∧
    (Ellipsoid.create n a (.SemiMinorAxis c) b).celestial_body = b ∧ (Ellipsoid.create n a (.SemiMinorAxis c) b).semi_major_axis = a := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp [Ellipsoid.create, zero_lit]
  · simp [Ellipsoid.create, Ellipsoid.inverse_flattening', zero_lit]
  · simp [Ellipsoid.create, Ellipsoid.declared_inverse_flattening, zero_lit, h]
  · simp [Ellipsoid.create, Ellipsoid.semi_minor_axis, zero_lit, h]

private theorem flattened_minor (n c : String) (a rf : ℝ) (h : rf ≠ 0) :
    (Ellipsoid.flattened n c a rf).computed_semi_minor_axis.si_value = a * (1 - 1 / rf) := by
  unfold Ellipsoid.computed_semi_minor_axis Ellipsoid.flattened Ellipsoid.inverse_flattening'
  simp only [id_run, id_pure, id_bind, Measure.si_value, UnitOfMeasure.metre, num_mul, num_div, num_sub]
  rw [if_neg (by simpa [zero_lit] using h)]
  norm_num

/-- WGS 84 and GRS 80 have one semi-major axis, and semi-minor axes that differ by 0.10 to 0.11 mm. -/
theorem m1_wgs84_grs80 : (Ellipsoid.wgs84 (α := ℝ)).semi_major_axis.si_value = (Ellipsoid.grs80 (α := ℝ)).semi_major_axis.si_value ∧
    0.0001 < (Ellipsoid.wgs84 (α := ℝ)).computed_semi_minor_axis.si_value - (Ellipsoid.grs80 (α := ℝ)).computed_semi_minor_axis.si_value ∧
    (Ellipsoid.wgs84 (α := ℝ)).computed_semi_minor_axis.si_value - (Ellipsoid.grs80 (α := ℝ)).computed_semi_minor_axis.si_value < 0.00011 := by
  unfold Ellipsoid.wgs84 Ellipsoid.grs80
  rw [flattened_minor _ _ _ _ (by norm_num), flattened_minor _ _ _ _ (by norm_num)]
  exact ⟨rfl, by norm_num, by norm_num⟩

/-- Clarke 1880 (IGN) has the semi-minor axis of its definition, 6356515 m, to a tenth of a micrometre. -/
theorem m1_clarke_ign : |(Ellipsoid.clarke_1880_ign (α := ℝ)).computed_semi_minor_axis.si_value - 6356515| < 1e-7 := by
  unfold Ellipsoid.clarke_1880_ign
  rw [flattened_minor _ _ _ _ (by norm_num), abs_lt]
  constructor <;> norm_num

/-- Clarke 1866 is given by its two axes; the inverse flattening that follows is the published 294.978698214 to 1e-9. -/
theorem m1_clarke_1866 : (Ellipsoid.clarke_1866 (α := ℝ)).computed_semi_minor_axis.si_value = 6356583.8 ∧
    |(Ellipsoid.clarke_1866 (α := ℝ)).inverse_flattening' - 294.978698214| < 1e-9 := by
  constructor
  · simp only [Ellipsoid.clarke_1866, Ellipsoid.two_axis, Ellipsoid.computed_semi_minor_axis, id_run, id_pure, id_bind, Measure.si_value, UnitOfMeasure.metre, num_mul]
    norm_num
  · have e : (Ellipsoid.clarke_1866 (α := ℝ)).inverse_flattening' = 6378206.4 / (6378206.4 - 6356583.8) := by
      unfold Ellipsoid.clarke_1866 Ellipsoid.two_axis Ellipsoid.inverse_flattening'
      simp only [id_run, id_pure, id_bind]
      rw [if_neg (by show ¬ ((6378206.4 : ℝ) * 1.0 = 6356583.8 * 1.0); norm_num)]
      simp only [Measure.si_value, UnitOfMeasure.metre, num_mul, num_div, num_sub]
      norm_num
    rw [e, abs_lt]
    constructor <;> norm_num

/-- Paris is 2.5969213 grads east of Greenwich: 2° 20' 14.025". Both have the code of EPSG. -/
theorem m1_paris : (PrimeMeridian.greenwich (α := ℝ)).longitude'.si_value = 0 ∧
    (PrimeMeridian.paris (α := ℝ)).longitude'.si_value = (2 + 20 / 60 + 14.025012 / 3600) * (Real.pi / 180) ∧
    (PrimeMeridian.paris (α := ℝ)).identifiers = #[Identifier.new (α := ℝ) "EPSG" "8903"] ∧
    (PrimeMeridian.greenwich (α := ℝ)).identifiers = #[Identifier.new (α := ℝ) "EPSG" "8901"] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [PrimeMeridian.greenwich, PrimeMeridian.longitude', Measure.si_value, num_mul]; norm_num
  · simp only [PrimeMeridian.paris, PrimeMeridian.longitude', Measure.si_value, UnitOfMeasure.grad, num_mul, num_div, num_pi, show (200.0 : ℝ) = 200 by norm_num]; ring
  · simp [PrimeMeridian.paris, PrimeMeridian.identifiers, Identified.with_id, Identified.named]
  · simp [PrimeMeridian.greenwich, PrimeMeridian.identifiers, Identified.with_id, Identified.named]

/-- A meridian keeps the angle it was given, in its unit. -/
theorem m1_meridian (n : String) (m : Measure ℝ) : (PrimeMeridian.create n m).longitude' = m ∧ (PrimeMeridian.create n m).name = n ∧
    (PrimeMeridian.create n m).identifiers = #[] ∧ (Meridian.create m).longitude' = m := ⟨rfl, rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.model
