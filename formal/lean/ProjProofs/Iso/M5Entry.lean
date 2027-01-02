import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.projstring.s03
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.projstring.s06
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.iso19111.model.s04

/-! # `iso19111`: what the readers and writers of PROJ strings refuse at the door -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projstring
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- The value of a token is the first of that name; without any it is empty. -/
theorem m5_token (t : Array (String × String)) (k v : String) (h : token (α := α) t k = v) (hv : v ≠ "") : (k, v) ∈ t := by
  unfold token at h
  cases e : t.find? (fun x => decide (x.1 = k)) with
  | none =>
    have e' : (t.find? fun ((name, _) : String × String) => decide (name = k)) = none := e
    rw [e'] at h; exact absurd h.symm hv
  | some p =>
    have e' : (t.find? fun ((name, _) : String × String) => decide (name = k)) = some p := e
    rw [e'] at h
    have a := Array.mem_of_find?_eq_some e
    have b := of_decide_eq_true (Array.find?_some (p := fun x : String × String => decide (x.1 = k)) e)
    obtain ⟨x, y⟩ := p
    cases h; cases b; exact a

/-- The scale factor has two spellings, `k` and `k_0`. -/
theorem m5_scale_key (k : String) : is_scale_key (α := α) k = true ↔ k = "k" ∨ k = "k_0" := by
  unfold is_scale_key; simp

/-- `etmerc` is read as `tmerc`, with the same parameters; a projection that has one spelling is left as it is. -/
theorem m5_method_spelling (t : Array (String × String)) (e : Ellipsoid α) (p : String) :
    method_spelling "etmerc" t e = .ok ("tmerc", t) ∧
    (p ∉ ["etmerc", "somerc", "cea"] → method_spelling p t e = .ok (p, t)) ∧
    (param_token (α := α) t "lat_ts" = none → param_token (α := α) t "k" = none → method_spelling "cea" t e = .ok ("cea", t)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h1, h2, h3⟩ := h
    unfold method_spelling
    simp only [h1, h2, h3, false_and, ite_false]; rfl
  · intro h k
    unfold method_spelling
    simp only [h, k, show ¬ ("cea" = "etmerc") by decide, show ¬ ("cea" = "somerc") by decide, ite_false, Option.isNone_none, and_self, ite_true]
    rfl

/-- The steps from a source to a target: a vertical target is not a projection, and a geographic target needs a geographic source. -/
theorem m5_projection_refused (s : Crs α) (v : VerticalCRS α) (p : ProjectedCRS α) (g : GeographicCRS α) :
    projection_steps s (.Vertical v) = .error (.Format "this operation is not a projection of the source CRS") ∧
    projection_steps (.Projected p) (.Geographic g) = .error (.Format "the source CRS is not geographic") := ⟨rfl, rfl⟩

/-- A text that is not a pipeline, or a pipeline without step, gives no CRS. -/
theorem m5_not_a_pipeline (d : String) :
    (parse_pipeline (α := α) d = none → (pipeline_crs d : Except FactoryError (Crs α)) = .error (.Invalid (UNSUPPORTED_PIPELINE_CRS (α := α)))) ∧
    (∀ q, parse_pipeline (α := α) d = some q → q.steps = #[] →
      (pipeline_crs d : Except FactoryError (Crs α)) = .error (.Invalid (UNSUPPORTED_PIPELINE_CRS (α := α)))) := by
  unfold pipeline_crs
  refine ⟨fun h => by rw [h]; rfl, ?_⟩
  intro q h k
  rw [h]
  simp only [Rs.okOr, bind, Except.bind, k]
  rfl

/-- A definition whose datum is refused is refused with the same error, for a spherical CRS and for a projection kept as it is written. -/
theorem m5_datum_error (t : Array (String × String)) (e : FactoryError)
    (h : (datum_from_proj t : Except FactoryError (GeodeticReferenceFrame α)) = .error e) :
    (spherical_from_proj_string t : Except FactoryError (Crs α)) = .error e ∧
    (proj_based_shell t : Except FactoryError (ProjectedCRS α)) = .error e := by
  unfold spherical_from_proj_string proj_based_shell
  constructor <;> (rw [h]; rfl)

/-- The same for the geographic CRS of a pipeline. -/
theorem m5_geographic_pipeline (s : Array PipeStep) (i j : Option Int) (e : FactoryError)
    (h : (datum_from_proj (step_tokens (α := α) (Rs.idx s 0)) : Except FactoryError (GeodeticReferenceFrame α)) = .error e) :
    (geographic_from_pipeline s i j : Except FactoryError (Crs α)) = .error e := by
  unfold geographic_from_pipeline
  dsimp only
  rw [h]; rfl

/-- A projection of a pipeline on another meridian than its geographic step is refused. -/
theorem m5_two_meridians (s : Array PipeStep) (x : PipelineProj) (h : x.anchor ≠ x.proj)
    (k : Rs.eqIgnoreCase (step_value (α := α) (Rs.idx s x.anchor) "pm") (step_value (α := α) (Rs.idx s x.proj) "pm") = false) :
    (projected_from_pipeline s x : Except FactoryError (Crs α)) = .error (.Invalid "inconsistent pm values between geogCRS and projectedCRS") := by
  unfold projected_from_pipeline
  simp only [h, k, ne_eq, not_false_iff, Bool.false_eq_true, ite_true]
  rfl

end ProjModel.Gen.iso19111.projstring

namespace ProjModel.Gen.iso19111.transform_export
open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.pipeline

variable {α : Type} [Num α]

/-- A unit is written by its PROJ name, or by its size when it has none. -/
theorem m5_unit_text (u : UnitOfMeasure α) :
    (∀ n, projstring.proj_unit_name u = some n → unit_text u = n) ∧
    (projstring.proj_unit_name u = none → unit_text u = proj_number u.conversion_to_si) := by
  unfold unit_text
  exact ⟨fun n h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

/-- The Molodensky shift is between two geographic CRS: a projected source, and no source, are refused. -/
theorem m5_molodensky_ends (t : Transformation α) (p : ProjectedCRS α) (g : GeographicCRS α) (d : Option (Crs α)) (f : PipelineFormatter) :
    molodensky t (some (.Projected p)) d f = .error (.Format "Can apply Molodensky only to GeographicCRS") ∧
    molodensky t none d f = .error (.Format "Can apply Molodensky only to GeographicCRS") ∧
    molodensky t (some (.Geographic g)) (some (.Projected p)) f = .error (.Format "Can apply Molodensky only to GeographicCRS") := ⟨rfl, rfl, rfl⟩

/-- The axes of a derived CRS are those of its ellipsoidal system, in order. -/
theorem m5_derived_axes (d : niche.DerivedCRS α) (s : EllipsoidalCS α) (h : d.coordinate_system = .Ellipsoidal s) : derived_axes d = s.axes := by
  have h' : d.coordinate_system' = .Ellipsoidal s := h
  unfold derived_axes; rw [h']; rfl

/-- The two methods that take a velocity grid between geocentric CRS are refused from a geographic source, by their name. -/
theorem m5_grids_and_velocities (t : Transformation α) (g : GeographicCRS α) (d : Option (Crs α)) (f : PipelineFormatter) :
    position_vector_velocity_grid t (some (.Geographic g)) d f = .error (.Format ("Can apply " ++ t.method.name ++ " only to a geocentric CRS")) ∧
    geocentric_translation_grid_and_velocity t (some (.Geographic g)) d f =
      .error (.Format ("Can apply " ++ t.method.name ++ " only to a geocentric CRS")) := by
  have e : ∀ m, geocentric_endpoints (some (.Geographic g)) d m = .error (.Format ("Can apply " ++ m ++ " only to a geocentric CRS")) := by
    intro m
    rcases d with _ | c
    · rfl
    · cases c <;> rfl
  unfold position_vector_velocity_grid geocentric_translation_grid_and_velocity Transformation.method' OperationMethod.name'
  dsimp only
  constructor <;> (rw [e]; rfl)

end ProjModel.Gen.iso19111.transform_export

namespace ProjModel.Gen.iso19111.model
open LotC

variable {α : Type} [Num α]

/-- A conversion is UTM exactly when a zone is recognised, and the zone and the hemisphere are the ones found. -/
theorem m5_is_utm (c : Conversion α) :
    (c.is_utm = none ↔ c.utm_zone = none) ∧
    (∀ z, c.utm_zone = some (z, .North) → c.is_utm = some (z, .North)) ∧ (∀ z, c.utm_zone = some (z, .South) → c.is_utm = some (z, .South)) := by
  unfold Conversion.is_utm
  exact ⟨Option.map_eq_none_iff, fun z h => by rw [h]; rfl, fun z h => by rw [h]; rfl⟩

end ProjModel.Gen.iso19111.model
