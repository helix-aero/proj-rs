import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s16
import ProjModel.Gen.iso19111.bound_ops.s09
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03

/-! # `iso19111`: units of a pipeline, geocentric strings, and the ends of operations -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projstring
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- A geographic step without unit step is in degrees. -/
theorem m5_unit_default (s : Array PipeStep) (i : Int) : angular_unit s i none = .ok (UnitOfMeasure.degree (α := α)) := rfl

/-- After the geographic step a unit step goes from radians to the unit of the CRS: degrees or grads. Before it, the step is read the
other way round. -/
theorem m5_unit_after (s : Array PipeStep) (i j : Int) (n : (Rs.idx s j).inverted = false)
    (a : step_value (α := α) (Rs.idx s j) "xy_in" = "rad") :
    (¬ j < i → step_value (α := α) (Rs.idx s j) "xy_out" = "deg" → angular_unit s i (some j) = .ok (UnitOfMeasure.degree (α := α))) ∧
    (¬ j < i → step_value (α := α) (Rs.idx s j) "xy_out" = "grad" → angular_unit s i (some j) = .ok (UnitOfMeasure.grad (α := α))) ∧
    (j < i → step_value (α := α) (Rs.idx s j) "xy_out" = "deg" →
      (angular_unit s i (some j) : Except FactoryError (UnitOfMeasure α)) = .error (.Invalid "unhandled values for xy_in and/or xy_out")) := by
  unfold angular_unit
  refine ⟨?_, ?_, ?_⟩ <;> intro h k <;> simp only [n, a, h, k, Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-- The string of PROJ kept with a geocentric CRS goes before the one built; without it the CRS needs axes in metres. -/
theorem m5_geocentric_string (g : GeocentricCRS α) :
    (∀ t, extension_proj g.identified = some t → g.export_to_proj_string = .ok t) ∧
    (extension_proj g.identified = none → Rs.getO g.coordinate_system.axes 0 = none →
      g.export_to_proj_string = .error (.Format "a geocentric CRS has no axis")) := by
  unfold GeocentricCRS.export_to_proj_string CartesianCS.axes'
  exact ⟨fun t h => by rw [h]; rfl, fun h k => by rw [h]; dsimp only; rw [k]; rfl⟩

/-- With `+geoc` a longitude-latitude definition is a spherical CRS, whatever its axes; an axis text that has not three letters is refused. -/
theorem m5_geographic_definition (t : Array (String × String)) :
    ((t.any fun p => decide (p.1 = "geoc")) = true → (geographic_from_proj_string t : Except FactoryError (Crs α)) = spherical_from_proj_string t) ∧
    (∀ d, (t.any fun p => decide (p.1 = "geoc")) = false → (datum_from_proj t : Except FactoryError (GeodeticReferenceFrame α)) = .ok d →
      (token (α := α) t "axis").isEmpty = false → Rs.slen (token (α := α) t "axis") ≠ 3 →
      (geographic_from_proj_string t : Except FactoryError (Crs α)) = .error (.Invalid ("Unhandled axis=" ++ token (α := α) t "axis"))) := by
  unfold geographic_from_proj_string
  constructor
  · intro h
    have h' : (t.any fun ((key, _) : String × String) => decide (key = "geoc")) = true := h
    simp only [h', ite_true]
  · intro d h k e l
    have h' : (t.any fun ((key, _) : String × String) => decide (key = "geoc")) = false := h
    simp only [h', k, e, l, Bool.false_eq_true, ite_false]
    rfl

/-- The parameters of a definition that has none are all used. -/
theorem m5_no_parameter (p : String) (k : ProjKind) (r : Array String) : has_unused_parameters (α := α) p k #[] r = false := by
  unfold has_unused_parameters; simp [Id.run]; rfl

end ProjModel.Gen.iso19111.projstring

namespace ProjModel.Gen.iso19111.model
open LotC

variable {α : Type} [Num α]

/-- The ends of an operation are those of the conversion, the transformation or the chain that it is. -/
theorem m5_operation_ends (c : Conversion α) (t : Transformation α) (k : ConcatenatedOperation α) :
    (CoordinateOperation.Conversion c).source_crs = c.source ∧ (CoordinateOperation.Conversion c).target_crs = c.target ∧
    (CoordinateOperation.Transformation t).source_crs = t.source ∧ (CoordinateOperation.Transformation t).target_crs = t.target ∧
    (CoordinateOperation.Concatenated k).source_crs = k.source ∧ (CoordinateOperation.Concatenated k).target_crs = k.target :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A chain that was not made from exported strings, or that misses an end, is not turned into one transformation. -/
theorem m5_no_based_transformation (k : ConcatenatedOperation α) (h : k.proj_based = none ∨ k.source = none ∨ k.target = none) :
    k.proj_based_transformation = .ok none := by
  have e : k.is_proj_based = false := by
    unfold ConcatenatedOperation.is_proj_based
    rcases h with h | h | h <;> simp [h]
  unfold ConcatenatedOperation.proj_based_transformation
  simp only [e, Bool.false_eq_true, not_false_iff, ite_true]; rfl

end ProjModel.Gen.iso19111.model

namespace ProjModel.Gen.iso19111.bound_ops
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- Two geographic CRS are compared by the criterion `Equivalent`; any other pair of CRS by the general comparison. -/
theorem m5_crs_equivalent (g h : GeographicCRS α) (v w : VerticalCRS α) :
    crs_equivalent (.Geographic g) (.Geographic h) = g.is_equivalent_to_with h .Equivalent ∧
    crs_equivalent (.Vertical v) (.Vertical w) = (Crs.Vertical v).is_equivalent_to (.Vertical w) := ⟨rfl, rfl⟩

end ProjModel.Gen.iso19111.bound_ops
