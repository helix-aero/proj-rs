import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.transform_export.s04
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.iso19111.transform_export.s09

/-! # `iso19111::transform_export`: the choices and the refusals before a step is written -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.transform_export
open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.pipeline

variable {α : Type} [Num α]

/-- The code of the method counts when it is an EPSG one that can be read and is not 0; without it the name of the method decides. -/
theorem m5_method_code (t : Transformation α) (c : Int) (n : c ≠ 0) :
    (t.method.code_space = "EPSG" → (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) t.method.code).toOption = some c → epsg_method_code t = c) ∧
    (t.method.code_space ≠ "EPSG" → epsg_method_code t = ((parammap.method_by_name (α := α) t.method.name).map (·.epsg_code)).getD 0) := by
  unfold epsg_method_code Transformation.method' OperationMethod.code_space' OperationMethod.code' OperationMethod.name'
  constructor
  · intro h k
    simp only [Id.run, pure, bind, h, k, ite_true, Option.getD_some, n, ne_eq, not_false_iff]
  · intro h
    simp only [Id.run, pure, bind, h, ite_false, ne_eq, not_true]

/-- A measure asked by name comes from a parameter whose name matches, and that holds this measure. -/
theorem m5_by_name (t : Transformation α) (n : String) (m : Measure α) (h : measure_by_name t n = some m) :
    ∃ p ∈ t.parameters, buildop.names_match (α := α) p.name n = true ∧ p.value = .Measure m := by
  unfold measure_by_name at h
  obtain ⟨l, p, r, e, h1, _⟩ := Array.findSome?_eq_some_iff.mp h
  have e' : t.parameters = l.push p ++ r := e
  refine ⟨p, by rw [e']; simp, ?_⟩
  split_ifs at h1 with q
  refine ⟨q, ?_⟩
  unfold Parameter.value' at h1
  split at h1
  · rename_i v; cases h1; exact v
  · cases h1

/-- A vertical unit conversion by its factor writes nothing for the metre, and the PROJ unit when the factor has a name. -/
theorem m5_vertical_factor (k : α) (f : PipelineFormatter) :
    (proj_linear_name k = some "m" → change_vertical_unit_by_factor k f = f) ∧
    (∀ n, proj_linear_name k = some n → n ≠ "m" → change_vertical_unit_by_factor k f =
      PipelineFormatter.add_param (α := α) (PipelineFormatter.add_param (α := α) (PipelineFormatter.add_step (α := α) f "unitconvert") "z_in" n) "z_out" "m") := by
  unfold change_vertical_unit_by_factor export_vertical_unit_factor
  constructor
  · intro h; simp only [Id.run, pure, bind, h, ite_true]
  · intro n h k'
    have q : ¬ (some n = some "m") := fun e => k' (Option.some.inj e)
    simp only [Id.run, pure, bind, h, q, ite_false]

/-- The factor of a change of vertical unit is that of the parameter 1051, and the operation is never refused. -/
theorem m5_vertical_unit (t : Transformation α) (f : PipelineFormatter) :
    change_vertical_unit t f = .ok (change_vertical_unit_by_factor (si_value t 1051) f) := rfl

/-- A derived geographic CRS is recognised by its kind and by a geographic base; both come from it. -/
theorem m5_derived_geographic (c : Crs α) (d : niche.DerivedCRS α) (b : GeographicCRS α) (h : derived_geographic c = some (d, b)) :
    c = .Derived d ∧ d.kind = .Geographic ∧ projstring.geographic_of d.base_crs = some b := by
  unfold derived_geographic at h
  simp only [Id.run, pure, bind] at h
  split at h
  · rename_i x
    split_ifs at h with q
    obtain ⟨y, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact ⟨rfl, not_not.mp q, h1⟩
  · cases h

/-- A vertical offset is between two vertical CRS; a geographic CRS on one side, or a CRS that is missing, is refused. -/
theorem m5_vertical_pair (v w : VerticalCRS α) (g : GeographicCRS α) (c : Option (Crs α)) :
    vertical_pair (some (.Vertical v)) (some (.Vertical w)) = .ok (v.coordinate_system.axis, w.coordinate_system.axis) ∧
    vertical_pair (some (.Geographic g)) (some (.Vertical w)) = .error (.Format "Can apply Vertical offset only to VerticalCRS") ∧
    vertical_pair (some (.Vertical v)) (some (.Geographic g)) = .error (.Format "Can apply Vertical offset only to VerticalCRS") ∧
    vertical_pair none (some (.Vertical w)) = .error (.Format "Can apply Vertical offset only to VerticalCRS") := ⟨rfl, rfl, rfl, rfl⟩

/-- The geographic CRS of an end: itself, that under a bound CRS, or the first one of a compound CRS; a projected CRS has none. -/
theorem m5_extract_geographic (g : GeographicCRS α) (p : ProjectedCRS α) (v : Crs α) (b : BoundCRS α) (k : CompoundCRS α)
    (hb : b.source = .Geographic g) (hk : k.components = #[.Geographic g, v]) :
    extract_geographic (.Geographic g) = some g ∧ extract_geographic (.Bound b) = some g ∧ extract_geographic (.Compound k) = some g ∧
    extract_geographic (.Projected p) = none := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · show projstring.geographic_of b.source = some g; rw [hb]; rfl
  · unfold extract_geographic CompoundCRS.components'
    simp only [hk]; rfl

/-- Without an ellipsoid nothing is added to the last step. -/
theorem m5_no_ellipsoid (f : PipelineFormatter) : ellipsoid_steps (none : Option (Ellipsoid α)) f = f := rfl

/-- The epoch of the frame of a CRS is required, and the refusal names the method and the side. -/
theorem m5_anchor (m r : String) : anchor_years (none : Option (Crs α)) m r =
    .error (.Format ("For " ++ m ++ ", missing epoch for " ++ r ++ " CRS")) := rfl

/-- The units of a CRS without axis are refused; those of a projected CRS are those of its Cartesian axes. -/
theorem m5_axes_needed (p : ProjectedCRS α) (f : PipelineFormatter) :
    horizontal_unit_and_axis_swap (#[] : Array (Axis α)) f = .error (.Format "a geographic CRS has no axis") ∧
    projected_unit_and_axis_swap p f = cartesian_unit_and_axis_swap p.coordinate_system.axes f := ⟨rfl, rfl⟩

/-- A formatter that leaves out the grids writes no grid step, whatever the operation. -/
theorem m5_grids_left_out (t : Transformation α) (s d : Option (Crs α)) (f : PipelineFormatter) (h : f.grid_steps = false) :
    grid_shift t s d f = .ok (false, f) := by
  unfold grid_shift PipelineFormatter.grid_steps'
  simp only [h, Bool.false_eq_true, not_false_iff, ite_true]; rfl

/-- A grid of geocentric shifts needs a file, then a geographic source: a geocentric one is refused by name. -/
theorem m5_geocentric_grid (t : Transformation α) (d : Option (Crs α)) (g : GeocentricCRS α) (f : PipelineFormatter) :
    (∀ e, primary_grid t = .error e → geocentric_grid t none d f = .error e) ∧
    (∀ s, primary_grid t = .ok s → geocentric_grid t (some (.Geodetic (.Geocentric g))) d f = .error (geographic_required (α := α) "xyzgridshift")) := by
  unfold geocentric_grid
  exact ⟨fun e h => by rw [h]; rfl, fun s h => by rw [h]; rfl⟩

/-- Velocities on geocentric CRS are refused when an end is geographic. -/
theorem m5_geocentric_velocity (t : Transformation α) (g : GeographicCRS α) (d : Option (Crs α)) (f : PipelineFormatter) :
    geocentric_velocity_grid t (some (.Geographic g)) d f = .error (.Format ("Can apply " ++ t.method.name ++ " only to a geocentric CRS")) := by
  have e : ∀ m, geocentric_endpoints (some (.Geographic g)) d m = .error (.Format ("Can apply " ++ m ++ " only to a geocentric CRS")) := by
    intro m
    rcases d with _ | c
    · rfl
    · cases c <;> rfl
  unfold geocentric_velocity_grid Transformation.method' OperationMethod.name'
  dsimp only
  rw [e]; rfl

/-- A point motion by another method than the three with a grid is refused by the name of the operation. -/
theorem m5_point_motion (t : Transformation α) (f : PipelineFormatter) (h1 : epsg_method_code t ≠ METHOD_POINT_MOTION_CANADA_NTV2_VEL (α := α))
    (h2 : epsg_method_code t ≠ METHOD_POINT_MOTION_GEOG3D_NEU_NTV2_VEL (α := α))
    (h3 : epsg_method_code t ≠ METHOD_POINT_MOTION_GEOCEN_NEU_GRAVSOFT (α := α)) :
    point_motion_velocity_grid t f = .error (.Format ("Unimplemented " ++ t.name)) := by
  unfold point_motion_velocity_grid
  simp only [h1, h2, h3, or_self, decide_false, Bool.false_eq_true, not_false_iff, ite_true]; rfl

/-- A rotation of longitude is between two geographic CRS: another source, or none, is refused by the name of the method. -/
theorem m5_longitude_rotation (t : Transformation α) (p : ProjectedCRS α) (d : Option (Crs α)) (f : PipelineFormatter) :
    longitude_rotation t (some (.Projected p)) d f = .error (.Format ("Can apply " ++ t.method.name ++ " only to GeographicCRS")) ∧
    longitude_rotation t none d f = .error (.Format ("Can apply " ++ t.method.name ++ " only to GeographicCRS")) := ⟨rfl, rfl⟩

/-- A grid of vertical velocities needs the geographic CRS of the grid. -/
theorem m5_vertical_velocity (t : Transformation α) (s d : Option (Crs α)) (f : PipelineFormatter) (h : t.interpolation_crs = none) :
    vertical_velocity_grid t s d f = .error (.Format ("Can apply " ++ t.method.name ++ " only to a GeographicCRS interpolation CRS")) := by
  unfold vertical_velocity_grid; rw [h]; rfl

/-- An interpolation CRS that is vertical or geocentric adds no step. -/
theorem m5_interpolation_axes (v : VerticalCRS α) (g : GeocentricCRS α) (f : PipelineFormatter) :
    interpolation_axes (.Vertical v) f = .ok f ∧ interpolation_axes (.Geodetic (.Geocentric g)) f = .ok f := ⟨rfl, rfl⟩

/-- A triangulated vertical offset (EPSG method 1137) is refused between CRS that are not vertical. -/
theorem m5_tin_vertical (t : Transformation α) (g : GeographicCRS α) (d : Option (Crs α)) (f : PipelineFormatter)
    (h : epsg_method_code t = METHOD_TIN_VERTICAL (α := α)) :
    tin_shift t (some (.Geographic g)) d f = .error (.Format ("Can apply " ++ t.method.name ++ " only to VerticalCRS")) := by
  unfold tin_shift
  simp only [h, ite_true, Bool.false_eq_true, not_false_iff, true_or]; rfl

/-- The method of PROJ from heights to ellipsoidal heights is recognised by name; another method writes nothing. -/
theorem m5_height_method (t : Transformation α) (d : Option (Crs α)) (f : PipelineFormatter)
    (h : Rs.eqIgnoreCase t.method.name "GravityRelatedHeight to Geographic3D" = false)
    (k : Rs.stripPrefix (Rs.lower t.method.name) (Rs.pStr "inverse of ") = none) : height_to_geog3d_grid_shift t d f = .ok (false, f) := by
  unfold height_to_geog3d_grid_shift Transformation.method' OperationMethod.name'
  simp only [h, k, Option.map_none, Option.getD_none, Bool.false_eq_true, not_false_iff, and_self, ite_true]; rfl

/-- The ellipsoid is written after the step for a geocentric CRS only. -/
theorem m5_geocentric_ellipsoid (g : GeographicCRS α) (c : GeocentricCRS α) (f : PipelineFormatter) :
    geocentric_ellipsoid_steps (.Geographic g) f = f ∧
    geocentric_ellipsoid_steps (.Geodetic (.Geocentric c)) f = ellipsoid_steps ((geocentric_frame c).map (·.ellipsoid)) f := ⟨rfl, rfl⟩

/-- A transformation built from exported strings is known by its method, and by nothing else. -/
theorem m5_built_from_exports (t : Transformation α) : t.is_built_from_exports = true ↔ t.method.name = PROJ_BASED_METHOD (α := α) :=
  decide_eq_true_iff

/-- The two ends of a Helmert shift: a projected or a vertical CRS has no geocentric form and is refused. -/
theorem m5_setup_refused (v : VerticalCRS α) (p : PushV3) (f : PipelineFormatter) :
    setup_source (.Vertical v) p f = .error (not_geodetic_or_geographic (α := α) "Helmert") ∧
    setup_target (.Vertical v) p f = .error (not_geodetic_or_geographic (α := α) "Helmert") := ⟨rfl, rfl⟩

end ProjModel.Gen.iso19111.transform_export
