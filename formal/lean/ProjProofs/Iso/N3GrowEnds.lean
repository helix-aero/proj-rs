import ProjProofs.Iso.N3Grow

/-! # What an exporter does to the formatter: the methods between two CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Grow
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.model LotC
open ProjModel.Gen.iso19111.transform_export

variable {α : Type} [Num α]

section leaves
theorem n_ellipsoid (e : Option (Ellipsoid α)) {f g : PipelineFormatter} (h : New f g) : New f (ellipsoid_steps e g) := by
  unfold ellipsoid_steps
  simp only [id_run, id_pure, id_bind]
  split
  · exact array_inv _ g _ (fun _ s => New f s) (New f) h (fun _ s => s) fun i hi s hs =>
      Or.inr ⟨_, rfl, hs.add_param _ _⟩
  · exact h

theorem n_geocentric_ellipsoid (c : Crs α) {f g : PipelineFormatter} (h : New f g) : New f (geocentric_ellipsoid_steps c g) := by
  unfold geocentric_ellipsoid_steps
  simp only [id_run, id_pure, id_bind]
  split
  · exact n_ellipsoid _ h
  · exact h

/-- `axis_order_reversal`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_axis_order_reversal (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (axis_order_reversal source target f) := by
  unfold axis_order_reversal
  n3_walk

/-- `geographic_export`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geographic_export (crs : (GeographicCRS α)) (f : PipelineFormatter) : Good (Grow f) (geographic_export crs f) := by
  unfold geographic_export
  n3_walk

/-- `geodetic_export`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geodetic_export (geodetic : (Geodetic α)) (f : PipelineFormatter) : Good (Grow f) (geodetic_export geodetic f) := by
  unfold geodetic_export
  n3_walk

/-- `geographic_geocentric_end`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geographic_geocentric_end (geodetic : (Geodetic α)) (f : PipelineFormatter) : Good (Grow f) (geographic_geocentric_end geodetic f) := by
  unfold geographic_geocentric_end
  n3_walk

/-- `geographic_geocentric`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geographic_geocentric (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (geographic_geocentric source target f) := by
  unfold geographic_geocentric
  n3_walk

/-- `geographic_offsets`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geographic_offsets (conversion : (Conversion α)) (source : (Crs α)) (target : (Crs α)) (f : PipelineFormatter) : Good (Grow f) (geographic_offsets conversion source target f) := by
  unfold geographic_offsets
  n3_walk

/-- `geodetic_proj_based`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geodetic_proj_based (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (geodetic_proj_based source target f) := by
  unfold geodetic_proj_based
  n3_walk

/-- `geographic_offset`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geographic_offset (operation : (Transformation α)) (code : Int) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (geographic_offset operation code source target f) := by
  unfold geographic_offset
  n3_walk

/-- `deformation_grid_shift`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_deformation_grid_shift (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow2 f) (deformation_grid_shift operation source target f) := by
  unfold deformation_grid_shift
  n3_walk

/-- `geoid_grid_shift`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geoid_grid_shift (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow2 f) (geoid_grid_shift operation source target f) := by
  unfold geoid_grid_shift
  n3_walk

/-- `tin_shift`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_tin_shift (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow2 f) (tin_shift operation source target f) := by
  unfold tin_shift
  n3_walk

/-- `height_to_geog3d_grid_shift`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_height_to_geog3d_grid_shift (operation : (Transformation α)) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow2 f) (height_to_geog3d_grid_shift operation target f) := by
  unfold height_to_geog3d_grid_shift
  n3_walk

/-- `longitude_rotation`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_longitude_rotation (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (longitude_rotation operation source target f) := by
  unfold longitude_rotation
  n3_walk

/-- `molodensky`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_molodensky (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (molodensky operation source target f) := by
  unfold molodensky
  n3_walk

/-- `vertical_velocity_grid`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_vertical_velocity_grid (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (vertical_velocity_grid operation source target f) := by
  unfold vertical_velocity_grid
  n3_walk

/-- `point_motion_velocity_grid`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_point_motion_velocity_grid (operation : (Transformation α)) (f : PipelineFormatter) : Good (Grow f) (point_motion_velocity_grid operation f) := by
  unfold point_motion_velocity_grid
  n3_walk

/-- `interpolation_axes`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_interpolation_axes (interpolation : (Crs α)) (f : PipelineFormatter) : Good (Grow f) (interpolation_axes interpolation f) := by
  unfold interpolation_axes
  n3_walk

/-- `geocentric_grid`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geocentric_grid (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (geocentric_grid operation source target f) := by
  unfold geocentric_grid
  n3_walk

/-- `setup_source`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_setup_source (crs : (Crs α)) (push_v3 : PushV3) (f : PipelineFormatter) : Good (Grow f) (setup_source crs push_v3 f) := by
  unfold setup_source
  n3_walk

/-- `setup_target`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_setup_target (crs : (Crs α)) (push_v3 : PushV3) (f : PipelineFormatter) : Good (Grow f) (setup_target crs push_v3 f) := by
  unfold setup_target
  n3_walk

/-- `geocentric_translation_grid_and_velocity`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geocentric_translation_grid_and_velocity (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (geocentric_translation_grid_and_velocity operation source target f) := by
  unfold geocentric_translation_grid_and_velocity
  n3_walk

/-- `geocentric_velocity_grid`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geocentric_velocity_grid (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (geocentric_velocity_grid operation source target f) := by
  unfold geocentric_velocity_grid
  n3_walk

/-- `helmert`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_helmert (operation : (Transformation α)) (kind : HelmertKind) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (helmert operation kind source target f) := by
  unfold helmert
  n3_walk

/-- `molodensky_badekas`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_molodensky_badekas (operation : (Transformation α)) (kind : MolodenskyBadekasKind) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (molodensky_badekas operation kind source target f) := by
  unfold molodensky_badekas
  n3_walk

/-- `position_vector_velocity_grid`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_position_vector_velocity_grid (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (position_vector_velocity_grid operation source target f) := by
  unfold position_vector_velocity_grid
  n3_walk

/-- `vertical_offset`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_vertical_offset (parameters : (Array (Parameter α))) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (vertical_offset parameters source target f) := by
  unfold vertical_offset
  n3_walk

/-- `vertical_offset_and_slope`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_vertical_offset_and_slope (parameters : (Array (Parameter α))) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (vertical_offset_and_slope parameters source target f) := by
  unfold vertical_offset_and_slope
  n3_walk

end leaves
end ProjModel.N3Grow
