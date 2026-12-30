import ProjProofs.LemmasC
import ProjProofs.Iso.BuildReads
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.buildop.s02
import ProjModel.Gen.iso19111.buildop.transformations.s01
import ProjModel.Gen.iso19111.buildop.transformations.s02
import ProjModel.Gen.iso19111.buildop.transformations.s03
import ProjModel.Gen.iso19111.model.s04

/-! # `iso19111::buildop`: the small methods of conversions, transformations and operations -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.model
open LotC ProjModel.Gen.iso19111.buildop

variable {α : Type} [Num α]

/-- Setting the accuracy to 0 changes the number and its text and nothing else; doing it twice is doing it once. -/
theorem m5_accuracy_zero (t : Transformation ℝ) :
    t.set_accuracy_zero = { t with accuracy := some 0.0, accuracy_text := some "0" } ∧
    t.set_accuracy_zero.set_accuracy_zero = t.set_accuracy_zero := ⟨rfl, rfl⟩

/-- Renaming a conversion keeps its method and its parameters, and the last name wins. -/
theorem m5_with_name (c : Conversion α) (n m : String) :
    (c.with_name n).identified.name = n ∧ (c.with_name n).method = c.method ∧ (c.with_name n).parameters = c.parameters ∧
    (c.with_name n).with_name m = c.with_name m := ⟨rfl, rfl, rfl, rfl⟩

/-- The epoch of an operation is known when just one of its two epochs is; two epochs, or none, give no epoch. -/
theorem m5_input_epoch (t : Transformation α) (a b : α) :
    (t.source_epoch = some a → t.target_epoch = none → (CoordinateOperation.Transformation t).input_epoch = some a) ∧
    (t.source_epoch = none → t.target_epoch = some b → (CoordinateOperation.Transformation t).input_epoch = some b) ∧
    (t.source_epoch = some a → t.target_epoch = some b → (CoordinateOperation.Transformation t).input_epoch = none) ∧
    (t.source_epoch = none → t.target_epoch = none → (CoordinateOperation.Transformation t).input_epoch = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h k <;> unfold CoordinateOperation.input_epoch CoordinateOperation.epochs <;>
    dsimp only <;> rw [h, k]

/-- The source and the target of an operation are those of the conversion, transformation or chain in it. -/
theorem m5_ends (o : CoordinateOperation α) : o.source_shared = o.source_crs ∧ o.target_shared = o.target_crs := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- `towgs84_lenient` gives the seven values where `towgs84_strict` does, and nothing where that one refuses. -/
theorem m5_towgs84_lenient (t : Transformation α) (v : Array α) :
    t.towgs84_lenient = some v ↔ t.towgs84_parameters = .ok (some v) := by
  unfold Transformation.towgs84_lenient Transformation.towgs84_parameters
  rcases t.towgs84_strict with _ | _ | w <;> simp [Except.toOption]

/-- The geoid file is given only by a method from gravity-related heights to ellipsoidal ones, and then by its parameter. -/
theorem m5_height_file (t : Transformation α) (f : String) (h : t.height_to_geographic_3d_filename = some f) :
    bound.geoid_file_parameter t = some f ∧
    (Rs.eqIgnoreCase t.method.name (bound.HEIGHT_TO_GEOG3D_METHOD (α := α)) = true ∨ bound.is_gravity_related_height t = true) := by
  unfold Transformation.height_to_geographic_3d_filename at h
  simp only [Id.run, pure, bind] at h
  split at h
  · cases h
  · rename_i q
    refine ⟨h, ?_⟩
    by_contra n
    exact q ⟨fun e => n (.inl e), fun e => n (.inr e)⟩

/-- Only the methods of EPSG for translations, offsets and rotations by one angle are inverted by a change of sign. -/
theorem m5_translation_inverse (t : Transformation α) :
    (t.method.epsg_text = "9603" → t.has_translation_inverse = true) ∧ (t.method.epsg_text = "9606" → t.has_translation_inverse = false) ∧
    (t.method.epsg_text = "9615" → t.has_translation_inverse = false) ∧ (t.method.epsg_text = "" → t.has_translation_inverse = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> unfold Transformation.has_translation_inverse <;> rw [h] <;> decide

/-- An operation has a rate only by the code of a time-dependent method or by a name that says so. -/
theorem m5_time_methods (t : Transformation α) (h : t.method.code_space ≠ "EPSG")
    (h1 : Rs.contains (Rs.lower t.method.name) (Rs.pStr "time dependent") = false)
    (h2 : Rs.contains (Rs.lower t.method.name) (Rs.pStr "time-dependent") = false) :
    t.requires_per_coordinate_input_time = false := by
  unfold Transformation.requires_per_coordinate_input_time
  simp only [h1, h2, h, decide_false, Bool.false_and, Bool.or_self]

/-- The conversion made from a method and its parameters has both as given, no name and no ends. -/
theorem m5_with_method (n s c : String) (ps : Array (Parameter α)) :
    let r := Conversion.create_with_method n s c ps
    r.method.name = n ∧ r.method.code = c ∧ r.parameters = ps ∧ r.source = none ∧ r.target = none ∧ r.inverted = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An operation made from a PROJ string has no parameter, and is refused exactly when the string nests pipelines. -/
theorem m5_proj_based (p : OpProps) (s : String) :
    (∀ e, reject_nested_pipeline (α := α) s = .error e → Conversion.create_proj_based (α := α) p s = .error e) ∧
    (reject_nested_pipeline (α := α) s = .ok () → ∃ c, Conversion.create_proj_based (α := α) p s = .ok c ∧
      c.method = OperationMethod.proj_based s ∧ c.parameters = #[]) := by
  unfold Conversion.create_proj_based
  exact ⟨fun e h => by rw [h]; rfl, fun h => by rw [h]; exact ⟨_, rfl, rfl, rfl⟩⟩

/-- The two old conventions of a rotated pole are the only methods with a pole string of their own. -/
theorem m5_pole_rotation (c : Conversion α) (h1 : Rs.eqIgnoreCase c.method.name "Pole rotation (GRIB convention)" = false)
    (h2 : Rs.eqIgnoreCase c.method.name "Pole rotation (netCDF CF convention)" = false) : c.pole_rotation_proj_string = none := by
  unfold Conversion.pole_rotation_proj_string
  have h1' : Rs.eqIgnoreCase c.method.name' "Pole rotation (GRIB convention)" = false := h1
  have h2' : Rs.eqIgnoreCase c.method.name' "Pole rotation (netCDF CF convention)" = false := h2
  simp only [h1', h2', Bool.false_eq_true, not_false_iff, and_self, ite_true]
  rfl

/-- A parameter that is missing is exported as 1 when it is a scale factor (8805), and as 0 otherwise. -/
theorem m5_proj_value_missing (c : Conversion α) (p : parammap.ParamMap) (h : c.measure_of p = none) :
    c.proj_value p = if p.epsg_code = 8805 then 1.0 else 0.0 := by
  unfold Conversion.proj_value
  rw [h]
  simp only [Id.run, pure, bind]

/-- A parameter that is there is exported in degrees when it is an angle, in SI units otherwise. -/
theorem m5_proj_value (c : Conversion α) (p : parammap.ParamMap) (m : Measure α) (h : c.measure_of p = some m) :
    c.proj_value p = if p.unit = .Angular then m.convert_to UnitOfMeasure.degree else m.si_value := by
  unfold Conversion.proj_value
  rw [h]
  simp only [Id.run, pure, bind]

/-- A value found by the code of its parameter is the one exported; the names are looked at only when no code matches. -/
theorem m5_measure_of (c : Conversion α) (p : parammap.ParamMap) (m : Measure α) (n : p.epsg_code ≠ 0)
    (h : c.measure_of_code p.epsg_code = some m) : c.measure_of p = some m := by
  unfold Conversion.measure_of
  simp only [Id.run, pure, bind, n, ne_eq, not_false_iff, ite_true, h]

/-- The methods without parameter: geographic to geocentric 9602, height to depth 1068 and the exchange of the
two axes, 9843 or 9844. -/
theorem m5_without_parameter (p : OpProps) (k : AxisOrderReversal) :
    (∃ c : Conversion ℝ, Conversion.create_geographic_geocentric p = .ok c ∧ c.method.code = "9602" ∧ c.parameters = #[]) ∧
    (∃ c : Conversion ℝ, Conversion.create_height_depth_reversal p = .ok c ∧ c.method.code = "1068" ∧ c.parameters = #[]) ∧
    (∃ c : Conversion ℝ, Conversion.create_axis_order_reversal k = .ok c ∧
      c.method.code = (match k with | .TwoD => "9843" | .Geographic3d => "9844") ∧ c.parameters = #[]) := by
  refine ⟨⟨_, rfl, rfl, by simp⟩, ⟨_, rfl, rfl, by simp⟩, ?_⟩
  cases k <;> exact ⟨_, rfl, rfl, by simp⟩

/-- The transformation by a geoid model keeps its two ends and its accuracy, reads the file given, and is named after both ends
when no name is given. -/
theorem m5_gravity_height (p : OpProps) (s t : Crs α) (f : String) (a : Option α) :
    let r := Transformation.create_gravity_related_height_to_geographic_3d p s t f a
    r.source = some s ∧ r.target = some t ∧ r.accuracy = a ∧
    r.identified.name = p.name.getD ("Transformation from " ++ s.name ++ " to " ++ t.name) ∧
    ∃ q, r.parameters = #[q] ∧ q.code = "8666" ∧ q.value = .Filename f :=
  ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.model

namespace ProjModel.Gen.iso19111.buildop
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- The code space of an inverse, and back: the inverse of the inverse of `EPSG` is `EPSG`. -/
theorem m5_inverse_code_space (s : String) (h : Rs.stripPrefix s (Rs.pStr "INVERSE(") = none) :
    inverse_code_space (α := α) s = "INVERSE(" ++ s ++ ")" ∧
    inverse_code_space (α := α) (inverse_code_space (α := α) "EPSG") = "EPSG" := by
  constructor
  · unfold inverse_code_space; rw [h]; rfl
  · unfold inverse_code_space; decide +kernel

/-- The lists of values of the constructors: the angles in degrees, then the scale, then the false offsets in metres. -/
theorem m5_value_lists (a b k e n : α) :
    angles_lengths a b e n = #[.angle a, .angle b, .length e, .length n] ∧ long_lengths b e n = #[.angle b, .length e, .length n] ∧
    angles_scale_lengths a b k e n = #[.angle a, .angle b, .scale k, .length e, .length n] := ⟨rfl, rfl, rfl⟩

/-- The two old names of WKT1 that have no row of their own. -/
theorem m5_parameter_code (n : String) :
    (names_match (α := α) n "Latitude of origin" = true → epsg_code_of_parameter_name (α := α) n = some 8801) ∧
    (names_match (α := α) n "Latitude of origin" = false → names_match (α := α) n "Scale factor" = true →
      epsg_code_of_parameter_name (α := α) n = some 8805) := by
  unfold epsg_code_of_parameter_name
  constructor
  · intro h; simp only [h, ite_true, Id.run, pure, bind]
  · intro h k; simp only [h, k, Bool.false_eq_true, ite_true, ite_false, Id.run, pure, bind]

/-- A method that the tables do not have is the only message of its validation. -/
theorem m5_validate_unknown (m : OperationMethod α) (ps : Array (Parameter α)) (h : find_for_validate m = none) :
    validate_method_parameters m ps = #["Unknown method " ++ m.name] := by
  unfold validate_method_parameters
  rw [h]; rfl

/-- The geodetic CRS that `+towgs84` starts from: a geographic or geodetic CRS itself, none for a vertical one. -/
theorem m5_towgs84_geodetic (g : GeographicCRS α) (d : GeodeticCRS α) (v : VerticalCRS α) :
    transformations.towgs84_geodetic (.Geographic g) = some (.Geographic g) ∧
    transformations.towgs84_geodetic (.Geodetic d) = some (.Geodetic d) ∧
    transformations.towgs84_geodetic (.Vertical v) = none := ⟨rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.buildop
