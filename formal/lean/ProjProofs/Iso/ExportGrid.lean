import ProjProofs.Iso.PipeHelmert
import ProjProofs.Core.PipeTextInvert
import ProjModel.Gen.iso19111.transform_export.s09

/-! # `iso19111::transform_export`: Cartesian grid offsets, vertical offset and slope, vertical grid multiplier -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.ExportGrid
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjModel.Gen.iso19111.projstring ProjProofs.PipeHelmert ProjProofs.PipeInv LotC

theorem built_steps (f : PipelineFormatter) (n : String) (ps : List (String × String)) :
    built f n ps = { f with steps := f.steps ++ #[⟨n, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩] } := by
  unfold built; rw [Array.push_eq_append]

/-! ## Vertical offset and slope -/

/-- A parameter of a list, in SI units, zero when absent. -/
noncomputable def siIn (ps : Array (Parameter ℝ)) (code : ℤ) : ℝ :=
  ((measure_in (α := ℝ) ps code).map (Measure.si_value (α := ℝ))).getD 0

/-- The `vertoffset` parameters: the evaluation point in degrees, the offset in metres, the slopes in arc-seconds. -/
noncomputable def slopeParams (ps : Array (Parameter ℝ)) : List (String × String) :=
  [("lat_0", proj_number (α := ℝ) (siIn ps 8617 * (180 / Real.pi))),
   ("lon_0", proj_number (α := ℝ) (siIn ps 8618 * (180 / Real.pi))),
   ("dh", proj_number (α := ℝ) (siIn ps 8603)),
   ("slope_lat", proj_number (α := ℝ) (siIn ps 8730 / (Real.pi / 180 / 3600))),
   ("slope_lon", proj_number (α := ℝ) (siIn ps 8731 / (Real.pi / 180 / 3600)))]

/-- The metres-to-`u` step, absent for a unit of factor 1. -/
noncomputable def unitTail (u : UnitOfMeasure ℝ) : Array Step :=
  if u.factor = 1 then #[] else
    #[⟨"unitconvert", false, #[⟨"z_in", "m"⟩,
      ⟨"z_out", (proj_unit_name (α := ℝ) u).getD (proj_number (α := ℝ) u.factor)⟩]⟩]

theorem unit_steps (u : UnitOfMeasure ℝ) (f : PipelineFormatter) :
    linear_unit_convert (α := ℝ) u f = { f with steps := f.steps ++ unitTail u } := by
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  unfold linear_unit_convert unitTail UnitOfMeasure.conversion_to_si
  by_cases h : u.factor = 1
  · simp [Id.run, num_eq, e1, h]
  · simp only [Id.run, id_pure, id_bind, num_eq, e1, decide_eq_true_eq, if_neg h, add_step_built, param_built]
    rcases proj_unit_name (α := ℝ) u with _ | n
    · simp only [Option.getD_none]; rw [number_built, built_steps]; rfl
    · simp only [Option.getD_some]; rw [built_steps]; rfl

theorem vertical_offset_and_slope_steps (ps : Array (Parameter ℝ)) (s t : VerticalCRS ℝ) (f : PipelineFormatter) :
    vertical_offset_and_slope (α := ℝ) ps (some (.Vertical s)) (some (.Vertical t)) f =
      .ok { f with steps := (f.steps ++ ((unitTail s.coordinate_system.axis.unit).map flip).reverse
        ++ #[⟨"vertoffset", false, ((slopeParams ps).map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩]
        ++ unitTail t.coordinate_system.axis.unit) } := by
  have pair : vertical_pair (α := ℝ) (some (.Vertical s)) (some (.Vertical t)) =
      .ok (s.coordinate_system.axis, t.coordinate_system.axis) := rfl
  have inv : PipelineFormatter.stop_inversion (α := ℝ) (linear_unit_convert (α := ℝ) s.coordinate_system.axis.unit
      (PipelineFormatter.start_inversion (α := ℝ) f)) =
      { f with steps := f.steps ++ ((unitTail s.coordinate_system.axis.unit).map flip).reverse } := by
    rw [start_inversion_eq, unit_steps]
    exact stop_inversion_eq _ f.steps _ f.inversions rfl rfl
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  have h180 : (180.0 : ℝ) = 180 := by norm_num
  have h3600 : (3600.0 : ℝ) = 3600 := by norm_num
  have hp : (Num.pi : ℝ) = Real.pi := rfl
  have deg : ∀ x : ℝ, x / (Real.pi / 180) = x * (180 / Real.pi) := fun x => by
    rw [div_eq_mul_inv, inv_div]
  have steps : ∀ (pre : Array Step) (a b c d e : ℝ),
      PipelineFormatter.add_number (α := ℝ) (PipelineFormatter.add_number (α := ℝ)
        (PipelineFormatter.add_number (α := ℝ) (PipelineFormatter.add_number (α := ℝ)
        (PipelineFormatter.add_number (α := ℝ)
        (PipelineFormatter.add_step (α := ℝ) { f with steps := pre } "vertoffset") "lat_0" a) "lon_0" b) "dh" c)
        "slope_lat" d) "slope_lon" e =
      { f with steps := pre ++ #[⟨"vertoffset", false, #[⟨"lat_0", proj_number (α := ℝ) a⟩,
        ⟨"lon_0", proj_number (α := ℝ) b⟩, ⟨"dh", proj_number (α := ℝ) c⟩, ⟨"slope_lat", proj_number (α := ℝ) d⟩,
        ⟨"slope_lon", proj_number (α := ℝ) e⟩]⟩] } := by
    intro pre a b c d e
    rw [add_step_built, number_built, number_built, number_built, number_built, number_built, built_steps]; rfl
  have si : ∀ code : ℤ, (Option.map (Measure.si_value (α := ℝ)) (measure_in (α := ℝ) ps code)).getD (0.0 : ℝ) =
      siIn ps code := fun code => by rw [z0]; rfl
  have degree : (Num.pi : ℝ) / (180.0 : ℝ) = Real.pi / 180 := by rw [hp, h180]
  have arc : ARC_SECOND (α := ℝ) = Real.pi / 180 / 3600 := (PipeHelmert.units).1
  unfold vertical_offset_and_slope slopeParams
  simp only [pair, Except.mapError, bind, Except.bind, Axis.unit', inv, num_div, si, degree, arc]
  rw [steps, unit_steps]
  simp only [deg, List.map_cons, List.map_nil]
  rfl

/-! ## Cartesian grid offsets -/

/-- The shift, absent when both offsets are zero. -/
noncomputable def shiftSteps (e n : ℝ) : Array Step :=
  if e = 0 ∧ n = 0 then #[] else
    #[⟨"affine", false, #[⟨"xoff", proj_number (α := ℝ) e⟩, ⟨"yoff", proj_number (α := ℝ) n⟩]⟩]

/-- `Cartesian grid offsets`: offsets 8728, 8729 in metres, between the unit and axis block of the source (inverted)
and that of the target. The blocks `A`, `B` are what `cartesian_unit_and_axis_swap` appends. -/
theorem cartesian_grid_offsets_steps (op : Transformation ℝ) (source target : Option (Crs ℝ)) (s t : Array (Axis ℝ))
    (hs : grid_offset_axes (α := ℝ) source = .ok s) (ht : grid_offset_axes (α := ℝ) target = .ok t)
    (f : PipelineFormatter) (A B : Array Step)
    (hA : ∀ g : PipelineFormatter, cartesian_unit_and_axis_swap (α := ℝ) s g = { g with steps := g.steps ++ A })
    (hB : ∀ g : PipelineFormatter, cartesian_unit_and_axis_swap (α := ℝ) t g = { g with steps := g.steps ++ B }) :
    cartesian_grid_offsets (α := ℝ) op source target f =
      .ok { f with steps := (f.steps ++ (A.map flip).reverse
        ++ shiftSteps (si_value (α := ℝ) op 8728) (si_value (α := ℝ) op 8729) ++ B) } := by
  have one : (1.0 : ℝ) = 1 := by norm_num
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  have inv : PipelineFormatter.stop_inversion (α := ℝ) (cartesian_unit_and_axis_swap (α := ℝ) s
      (PipelineFormatter.start_inversion (α := ℝ) f)) = { f with steps := f.steps ++ (A.map flip).reverse } := by
    rw [start_inversion_eq, hA]
    exact stop_inversion_eq _ f.steps A f.inversions rfl rfl
  have shift : ∀ (pre : Array Step) (a b : ℝ),
      PipelineFormatter.add_number (α := ℝ) (PipelineFormatter.add_number (α := ℝ)
        (PipelineFormatter.add_step (α := ℝ) { f with steps := pre } "affine") "xoff" a) "yoff" b =
      { f with steps := pre ++ #[⟨"affine", false, #[⟨"xoff", proj_number (α := ℝ) a⟩,
        ⟨"yoff", proj_number (α := ℝ) b⟩]⟩] } := by
    intro pre a b
    rw [add_step_built, number_built, number_built, built_steps]; rfl
  unfold cartesian_grid_offsets shiftSteps numeric
  simp only [hs, ht, bind, Except.bind, inv, num_eq, z0, one, num_div, div_one, decide_eq_true_eq]
  generalize si_value (α := ℝ) op 8728 = e
  generalize si_value (α := ℝ) op 8729 = n
  by_cases h : e = 0 ∧ n = 0
  · have c : ¬(¬e = 0 ∨ ¬n = 0) := by simp [h.1, h.2]
    simp only [if_neg c, if_pos h, hB, pure, Except.pure, Array.append_empty]
  · have c : ¬e = 0 ∨ ¬n = 0 := not_and_or.mp h
    simp only [if_pos c, if_neg h, shift, hB, pure, Except.pure]

/-! ## Vertical grid multipliers -/

/-- `VERTCON` grids are in millimetres unless converted to GeoTIFF: `+multiplier=0.001`, or 1 for a `.tif` name. -/
theorem vertcon_multiplier (op : Transformation ℝ) (f : PipelineFormatter) (file : String)
    (hc : epsg_method_code (α := ℝ) op = METHOD_VERTCON (α := ℝ))
    (hf : file_by_code (α := ℝ) op (PARAMETER_VERTICAL_OFFSET_FILE (α := ℝ)) = some file) :
    vertical_grid_shift (α := ℝ) op f = .ok (true,
      built f "vgridshift" [("grids", PipelineFormatter.grid_name (α := ℝ) f file),
        ("multiplier", proj_number (α := ℝ)
          (if Rs.contains (PipelineFormatter.grid_name (α := ℝ) f file) (Rs.pStr ".tif") = true then 1 else 0.001))]) := by
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold vertical_grid_shift
  simp only [hc, ↓reduceIte, hf, one, add_step_built, param_built, number_built, List.nil_append, List.cons_append]
  rfl

/-- The NRCan methods (their grids hold the opposite sign) write `+multiplier=-1`; the other regular vertical grid
methods write `+multiplier=1`. The file is the vertical offset file, else the geoid model difference file. -/
theorem vertical_grid_multiplier (op : Transformation ℝ) (f : PipelineFormatter) (file : String) (rev : Bool)
    (hc : epsg_method_code (α := ℝ) op ≠ METHOD_VERTCON (α := ℝ))
    (hr : rev = (decide (epsg_method_code (α := ℝ) op = METHOD_NRCAN_BYN (α := ℝ)) ||
      decide (epsg_method_code (α := ℝ) op = METHOD_NRCAN_GEOID_DIFFERENCE (α := ℝ))))
    (hm : rev = true ∨ (REGULAR_VERTICAL_GRID_METHODS (α := ℝ)).contains (epsg_method_code (α := ℝ) op) = true)
    (hf : (file_by_code (α := ℝ) op (PARAMETER_VERTICAL_OFFSET_FILE (α := ℝ))).or
      (file_by_code (α := ℝ) op (PARAMETER_GEOID_MODEL_DIFFERENCE_FILE (α := ℝ))) = some file) :
    vertical_grid_shift (α := ℝ) op f = .ok (true,
      built f "vgridshift" [("grids", PipelineFormatter.grid_name (α := ℝ) f file),
        ("multiplier", proj_number (α := ℝ) (if rev = true then -1 else 1))]) := by
  have one : (1.0 : ℝ) = 1 := by norm_num
  have mone : (-1.0 : ℝ) = -1 := by norm_num
  have c : ¬(¬rev = true ∧
      ¬(REGULAR_VERTICAL_GRID_METHODS (α := ℝ)).contains (epsg_method_code (α := ℝ) op) = true) := by
    rintro ⟨a, b⟩; rcases hm with h | h <;> contradiction
  unfold vertical_grid_shift
  simp only [if_neg hc, ← hr, if_neg c, hf, one, mone, add_step_built, param_built, number_built, List.nil_append,
    List.cons_append]
  rfl

end ProjProofs.ExportGrid
