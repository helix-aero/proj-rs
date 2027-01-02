import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.transform_export.s03
import ProjModel.Gen.iso19111.transform_export.s09
import ProjModel.Gen.iso19111.transform_export.s05

/-! # `iso19111::transform_export`: what each export accepts, and what it refuses -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.transform_export
open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.pipeline

variable {α : Type} [Num α]

/-- What a list search with an inner match gives, when it gives a file: a parameter that holds this file. -/
private theorem found {β γ : Type} (a : Array β) (g : β → Option γ) (c : γ) (h : a.findSome? g = some c) : ∃ p ∈ a, g p = some c := by
  obtain ⟨l, p, r, e, h1, _⟩ := Array.findSome?_eq_some_iff.mp h
  exact ⟨p, by rw [e]; simp, h1⟩

/-- The file asked by a code comes from a parameter with this EPSG code; asked by a name, from one with exactly this name. -/
theorem m5_files (t : Transformation α) (c : Int) (n f : String) :
    (file_by_code t c = some f → ∃ p ∈ t.parameters, p.epsg_code = c ∧ p.value = .Filename f) ∧
    (file_by_name t n = some f → ∃ p ∈ t.parameters, p.name = n ∧ p.value = .Filename f) := by
  constructor <;> intro h
  · obtain ⟨p, m, k⟩ := found _ _ _ h
    refine ⟨p, m, ?_⟩
    simp only [Id.run, pure, bind] at k
    split at k
    · cases k
    · rename_i q
      unfold Parameter.value' at k
      split at k
      · rename_i v; cases k; exact ⟨not_not.mp q, v⟩
      · cases k
  · obtain ⟨p, m, k⟩ := found _ _ _ h
    refine ⟨p, m, ?_⟩
    simp only [Id.run, pure, bind] at k
    split at k
    · cases k
    · rename_i q
      unfold Parameter.value' at k
      split at k
      · rename_i v; cases k; exact ⟨not_not.mp q, v⟩
      · cases k

/-- The velocity grid is the file 1050, or else the north component 1072; without either the operation is refused. -/
theorem m5_velocity_grid (t : Transformation α) :
    (∀ f, file_by_code t 1050 = some f → velocity_grid_file t = .ok f) ∧
    (file_by_code t 1050 = none → ∀ f, file_by_code t 1072 = some f → velocity_grid_file t = .ok f) ∧
    (file_by_code t 1050 = none → file_by_code t 1072 = none →
      velocity_grid_file t = .error (.Format "Missing parameter Point motion velocity grid file")) := by
  unfold velocity_grid_file PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE PARAMETER_POINT_MOTION_VELOCITY_NORTH_GRID_FILE
  refine ⟨?_, ?_, ?_⟩
  · intro f h; rw [h]; rfl
  · intro h f h'; rw [h, h']; rfl
  · intro h h'; rw [h, h']; rfl

/-- The target epoch is that of the parameter 1069, in years; it is required. -/
theorem m5_target_epoch (t : Transformation α) :
    (∀ y, epoch_years t 1069 = some y → target_epoch_years t = .ok y) ∧
    (epoch_years t 1069 = none → target_epoch_years t = .error (.Format "Missing parameter target epoch")) := by
  unfold target_epoch_years PARAMETER_TARGET_EPOCH
  exact ⟨fun y h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

/-- A value of a conversion comes from a measure of the parameter with that code, in SI units, and is 0 when there is none. -/
theorem m5_parameter_si (c : Conversion ℝ) (k : Int) (u : ℝ) :
    (parameter_si c k = 0 ∨ ∃ p ∈ c.parameters, ∃ m, p.epsg_code = k ∧ p.value = .Measure m ∧ parameter_si c k = m.si_value) ∧
    parameter_numeric c k u = parameter_si c k / u := by
  refine ⟨?_, rfl⟩
  unfold parameter_si
  generalize e : Array.findSome? _ _ = o
  cases o with
  | none => left; exact zero_lit
  | some x =>
    right
    obtain ⟨p, m, k'⟩ := found _ _ _ e
    simp only [Id.run, pure, bind] at k'
    split at k'
    · cases k'
    · rename_i q
      unfold Parameter.value' at k'
      split at k'
      · rename_i m' v; cases k'; exact ⟨p, m, m', not_not.mp q, v, rfl⟩
      · cases k'

/-- A geocentric method needs a geocentric CRS on both sides, not a spherical one nor a geographic one, and is refused by name. -/
theorem m5_geocentric_endpoints (a b : GeocentricCRS α) (g : GeographicCRS α) (s : SphericalGeodeticCRS α) (n : String) :
    geocentric_endpoints (some (.Geodetic (.Geocentric a))) (some (.Geodetic (.Geocentric b))) n =
      .ok (.Geodetic (.Geocentric a), .Geodetic (.Geocentric b)) ∧
    geocentric_endpoints (some (.Geodetic (.Geocentric a))) (some (.Geographic g)) n =
      .error (.Format ("Can apply " ++ n ++ " only to a geocentric CRS")) ∧
    geocentric_endpoints (some (.Geodetic (.Spherical s))) (some (.Geodetic (.Geocentric b))) n =
      .error (.Format ("Can apply " ++ n ++ " only to a geocentric CRS")) ∧
    geocentric_endpoints (some (.Geodetic (.Geocentric a))) none n =
      .error (.Format ("Can apply " ++ n ++ " only to a geocentric CRS")) := ⟨rfl, rfl, rfl, rfl⟩

/-- The unit steps of a geocentric CRS are refused for a geographic or a spherical one. -/
theorem m5_geocentric_unit (a : GeocentricCRS α) (g : GeographicCRS α) (s : SphericalGeodeticCRS α) (f : PipelineFormatter) :
    geocentric_unit (.Geocentric a) f = geocentric_unit_steps a.coordinate_system.axes f ∧
    geocentric_unit (.Geographic g) f = .error (not_geodetic_or_geographic (α := α) "Helmert") ∧
    geocentric_unit (.Spherical s) f = .error (not_geodetic_or_geographic (α := α) "Helmert") := by
  refine ⟨?_, rfl, rfl⟩
  unfold geocentric_unit
  dsimp only [GeocentricCRS.coordinate_system', CartesianCS.axes']
  cases geocentric_unit_steps a.coordinate_system.axes f <;> rfl

/-- The grid offsets are in the axes of a projected CRS as it is, in those of an engineering CRS only in metres; any other CRS is refused. -/
theorem m5_grid_offset_axes (p : ProjectedCRS α) (g : GeographicCRS α) (v : VerticalCRS α) :
    grid_offset_axes (some (.Projected p)) = .ok p.coordinate_system.axes ∧
    grid_offset_axes (some (.Geographic g)) = .error (.Format "Can apply Cartesian grid offsets only to ProjectedCRS or EngineeringCRS") ∧
    grid_offset_axes (some (.Vertical v)) = .error (.Format "Can apply Cartesian grid offsets only to ProjectedCRS or EngineeringCRS") ∧
    grid_offset_axes (none : Option (Crs α)) = .error (.Format "Can apply Cartesian grid offsets only to ProjectedCRS or EngineeringCRS") :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An operation between a geographic and a geocentric CRS is refused when both are geographic, both geocentric, or one is missing. -/
theorem m5_geographic_geocentric (g h : GeographicCRS α) (a b : GeocentricCRS α) (f : PipelineFormatter) (c : Option (Crs α)) :
    geographic_geocentric (some (.Geographic g)) (some (.Geographic h)) f = .error (invalid_geographic_geocentric (α := α)) ∧
    geographic_geocentric (some (.Geodetic (.Geocentric a))) (some (.Geodetic (.Geocentric b))) f =
      .error (invalid_geographic_geocentric (α := α)) ∧
    geographic_geocentric none c f = .error (invalid_geographic_geocentric (α := α)) := ⟨rfl, rfl, rfl⟩

/-- The axis of a vertical CRS; a CRS of another kind has none. -/
theorem m5_vertical_axis (v : VerticalCRS α) (g : GeographicCRS α) (p : ProjectedCRS α) :
    vertical_axis (some (.Vertical v)) = some v.coordinate_system.axis ∧ vertical_axis (some (.Geographic g)) = none ∧
    vertical_axis (some (.Projected p)) = none ∧ vertical_axis (none : Option (Crs α)) = none := ⟨rfl, rfl, rfl, rfl⟩

/-- Offsets apply to the axes of a geographic CRS, also under a bound one; a projected or vertical CRS is refused with the message given. -/
theorem m5_offset_axes (g : GeographicCRS α) (p : ProjectedCRS α) (v : VerticalCRS α) (b : BoundCRS α) (m : String)
    (hb : b.source = .Geographic g) :
    offset_axes (.Geographic g) m = .ok g.coordinate_system.axes ∧ offset_axes (.Bound b) m = .ok g.coordinate_system.axes ∧
    offset_axes (.Projected p) m = .error (.Format m) ∧ offset_axes (.Vertical v) m = .error (.Format m) := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  have d : ∀ n (c : Crs α), offset_axes.deep n.succ c m = offset_axes.once (offset_axes.deep n) c m := fun _ _ => rfl
  obtain ⟨n, hn⟩ : ∃ n, Rs.loopFuel = n + 1 := ⟨999999, by simp [Rs.loopFuel]⟩
  unfold offset_axes
  rw [hn]
  show offset_axes.deep (n + 1) b.source m = _
  rw [d, hb]
  rfl

/-- The order of two geographic axes is exchanged by one step; nothing else is written when the two units are the same. -/
theorem m5_axis_order_reversal (f : PipelineFormatter) (a b : Crs α) :
    axis_order_reversal none (some b) f = .ok (PipelineFormatter.add_param (α := α) (PipelineFormatter.add_step (α := α) f "axisswap") "order" "2,1") ∧
    (∀ g h, projstring.geographic_of a = some g → projstring.geographic_of b = some h →
      units_equivalent (Rs.idx g.coordinate_system.axes 0).unit (Rs.idx h.coordinate_system.axes 0).unit = true →
      axis_order_reversal (some a) (some b) f =
        .ok (PipelineFormatter.add_param (α := α) (PipelineFormatter.add_step (α := α) f "axisswap") "order" "2,1")) := by
  refine ⟨rfl, ?_⟩
  intro g h hg hh u
  unfold axis_order_reversal
  have u' : units_equivalent (Rs.idx (g.coordinate_system').axes' 0).unit' (Rs.idx (h.coordinate_system').axes' 0).unit' = true := u
  simp only [Option.bind_some, hg, hh, u', not_true, ite_false]
  rfl

/-- The offsets of a geographic CRS under a bound one are allowed, those of a compound CRS are not. -/
theorem m5_geographic_or_bound (g : GeographicCRS α) (k : CompoundCRS α) (v : VerticalCRS α) :
    geographic_or_bound_base (.Geographic g) = some g ∧ geographic_or_bound_base (.Compound k) = none ∧
    geographic_or_bound_base (.Vertical v) = none := ⟨rfl, rfl, rfl⟩

/-- The errors name the method that was asked. -/
theorem m5_errors (m : String) (t : Transformation α) :
    geographic_required (α := α) m = .Format ("Can apply " ++ m ++ " only to GeographicCRS") ∧
    not_geodetic_or_geographic (α := α) m = .Format ("Can apply " ++ m ++ " only to GeodeticCRS / GeographicCRS") ∧
    unimplemented t = .Format ("Unimplemented " ++ t.name) := ⟨rfl, rfl, rfl⟩

/-- The two grids of PROJ in GeoTIFF are recognised by name, forward or inverse, whatever the case. -/
theorem m5_gtiff_method :
    is_gtiff_method (α := α) "HORIZONTAL_SHIFT_GTIFF" = true ∧ is_gtiff_method (α := α) "inverse of General_Shift_GTIFF" = true ∧
    is_gtiff_method (α := α) "NTv2" = false := by
  unfold is_gtiff_method INVERSE_OF_PREFIX; decide

/-- A vertical grid is used only by the methods that have one, and only when the operation has the file: otherwise no step is written. -/
theorem m5_vertical_grid_unused (t : Transformation α) (f : PipelineFormatter)
    (h : epsg_method_code t ∉ [9658, 1112, 1126, 1071, 1080, 1084, 1085, 1129, 1101]) :
    vertical_grid_shift t f = .ok (false, f) := by
  unfold vertical_grid_shift
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have c : (REGULAR_VERTICAL_GRID_METHODS (α := α)).contains (epsg_method_code t) = false := by
    unfold REGULAR_VERTICAL_GRID_METHODS
    simp [h4, h5, h6, h7, h8, h9]
  simp only [METHOD_VERTCON, METHOD_NRCAN_BYN, METHOD_NRCAN_GEOID_DIFFERENCE, h1, h2, h3, c, decide_false, Bool.or_self, ite_false,
    Bool.false_eq_true, not_false_iff, and_self, ite_true]
  rfl

/-- A geoid grid is used only by a method of that kind, by code or by name: otherwise nothing is written and nothing is refused. -/
theorem m5_geoid_grid_unused (t : Transformation α) (s d : Option (Crs α)) (f : PipelineFormatter)
    (h : (GEOG3D_TO_HEIGHT_METHODS (α := α)).contains (epsg_method_code t) = false)
    (h' : Rs.startsWith (Rs.lower t.method.name) (Rs.pStr "geographic3d to gravityrelatedheight") = false) :
    geoid_grid_shift t s d f = .ok (false, f) := by
  unfold geoid_grid_shift
  have e : Rs.startsWith (Rs.lower t.method'.name') (Rs.pStr "geographic3d to gravityrelatedheight") = false := h'
  simp only [h, e, Bool.false_eq_true, not_false_iff, and_self, ite_true]
  rfl

/-- The deformation model of New Zealand is the method 1079 only, and needs its file. -/
theorem m5_deformation_unused (t : Transformation α) (s d : Option (Crs α)) (f : PipelineFormatter)
    (h : epsg_method_code t ≠ 1079 ∨ file_by_code t 1050 = none) : deformation_grid_shift t s d f = .ok (false, f) := by
  unfold deformation_grid_shift METHOD_NEW_ZEALAND_DEFORMATION_MODEL PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE
  rcases h with h | h
  · simp only [h, ne_eq, not_false_iff, ite_true]; rfl
  · by_cases k : epsg_method_code t = 1079
    · simp only [k, h, ne_eq, not_true, ite_false]; rfl
    · simp only [k, ne_eq, not_false_iff, ite_true]; rfl

/-- The seismic bin grid is refused when a bin width or the scale factor is 0, which would divide by 0. -/
theorem m5_seismic_zero (t : Transformation ℝ) (c : Int) (s : Option (Crs ℝ)) (f : PipelineFormatter)
    (h : si_value t 8737 = 0 ∨ numeric t 8738 1.0 = 0 ∨ numeric t 8739 1.0 = 0) :
    ∃ m, seismic_bin_grid t c s f = .error (.Format m) := by
  unfold seismic_bin_grid
  have z : ∀ x : ℝ, x = 0 → Num.eq x (0.0 : ℝ) := fun x hx => (hx.trans zero_lit.symm : x = 0.0)
  have g : ((Num.eq (si_value t 8737) (0.0 : ℝ)) ∨ (Num.eq (numeric t 8738 1.0) (0.0 : ℝ))) ∨ (Num.eq (numeric t 8739 1.0) (0.0 : ℝ)) := by
    rcases h with h | h | h
    · exact .inl (.inl (z _ h))
    · exact .inl (.inr (z _ h))
    · exact .inr (z _ h)
  simp only [g, ite_true]
  exact ⟨_, rfl⟩

/-- The frame of a geocentric CRS is its datum, or the first geodetic member of its ensemble. -/
theorem m5_frames (g : GeocentricCRS α) (s : SphericalGeodeticCRS α) (f : GeodeticReferenceFrame α) :
    (g.datum = some f → geocentric_frame g = some f) ∧ (s.datum = some f → spherical_frame s = some f) := by
  unfold geocentric_frame spherical_frame GeocentricCRS.datum'
  exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

end ProjModel.Gen.iso19111.transform_export
