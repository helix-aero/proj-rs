import ProjProofs.Iso.PipeHelmert
import ProjProofs.Core.PipeTextInvert
import ProjModel.Gen.iso19111.transform_export.s09

/-! # `iso19111::transform_export`: constant geoid heights, vertical offsets and epochs -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.ExportShift
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjModel.Gen.iso19111.projstring ProjProofs.PipeHelmert ProjProofs.PipeInv LotC

/-- The `z_out` text of a unit: its PROJ name, or else its factor. -/
noncomputable def zOut (u : UnitOfMeasure ℝ) : String :=
  (proj_unit_name (α := ℝ) u).getD (proj_number (α := ℝ) u.factor)

/-- The metres-to-`u` step, absent for a unit of factor 1. -/
noncomputable def unitTail (u : UnitOfMeasure ℝ) : Array Step :=
  if u.factor = 1 then #[] else #[⟨"unitconvert", false, #[⟨"z_in", "m"⟩, ⟨"z_out", zOut u⟩]⟩]

theorem built_steps (f : PipelineFormatter) (n : String) (ps : List (String × String)) :
    built f n ps = { f with steps := f.steps ++ #[⟨n, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩] } := by
  unfold built; rw [Array.push_eq_append]

theorem linear_unit_convert_steps (u : UnitOfMeasure ℝ) (f : PipelineFormatter) :
    linear_unit_convert (α := ℝ) u f = { f with steps := f.steps ++ unitTail u } := by
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  unfold linear_unit_convert unitTail UnitOfMeasure.conversion_to_si
  by_cases h : u.factor = 1
  · simp [Id.run, num_eq, e1, h]
  · simp only [Id.run, id_pure, id_bind, num_eq, e1, decide_eq_true_eq, if_neg h, add_step_built, param_built, zOut]
    rcases proj_unit_name (α := ℝ) u with _ | n
    · simp only [Option.getD_none]; rw [number_built, built_steps]; rfl
    · simp only [Option.getD_some]; rw [built_steps]; rfl

/-! ## Constant geoid height -/

/-- The height shift, absent when zero. -/
noncomputable def zShift (z : ℝ) : Array Step :=
  if z = 0 then #[] else #[⟨"affine", false, #[⟨"zoff", proj_number (α := ℝ) z⟩]⟩]

/-- The signed geoid height written as `zoff`. -/
noncomputable def heightShift (op : Transformation ℝ) : GeoidShift → ℝ
  | .Forward => -si_value (α := ℝ) op 8604
  | .InverseMethod => si_value (α := ℝ) op 8604

theorem write_vertical (op : Transformation ℝ) (v : VerticalCRS ℝ) (crs : Option (Crs ℝ)) (s : GeoidShift)
    (f : PipelineFormatter) (h : crs = some (.Vertical v)) :
    write_geoid_shift (α := ℝ) op crs s f =
      .ok { f with steps := f.steps ++ zShift (heightShift op s) ++ unitTail v.coordinate_system.axis.unit } := by
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  subst h
  unfold write_geoid_shift PARAMETER_GEOID_HEIGHT
  simp only [num_eq, zero_lit, e1, decide_eq_true_eq]
  dsimp only [VerticalCRS.coordinate_system', VerticalCS.axis', Axis.unit', UnitOfMeasure.conversion_to_si]
  cases s <;> simp only [heightShift] <;> generalize si_value (α := ℝ) op 8604 = N <;>
    by_cases h : N = 0 <;> by_cases h' : v.coordinate_system.axis.unit.factor = 1 <;>
    rcases hn : proj_unit_name (α := ℝ) v.coordinate_system.axis.unit with _ | n <;>
    simp only [h, h', hn, zShift, unitTail, zOut, neg_eq_zero, neg_zero, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, add_step_built, param_built, number_built, Option.getD_none, Option.getD_some] <;>
    simp [built, pure, Except.pure]

/-- `Geographic3D to GravityRelatedHeight` with a constant height `N` (parameter 8604, metres): the forward writes
`zoff = -N`, the inverse method `zoff = +N`, the same unit step follows both, and `N = 0` writes no shift. -/
theorem constant_geoid_height_pair (op : Transformation ℝ) (v : VerticalCRS ℝ) (f : PipelineFormatter) :
    constant_geoid_height (α := ℝ) op (some (.Vertical v)) f =
        .ok { f with steps := f.steps ++ zShift (-si_value (α := ℝ) op 8604) ++ unitTail v.coordinate_system.axis.unit } ∧
      inverse_constant_geoid_height (α := ℝ) op (some (.Vertical v)) f =
        .ok { f with steps := f.steps ++ zShift (si_value (α := ℝ) op 8604) ++ unitTail v.coordinate_system.axis.unit } := by
  constructor
  · unfold constant_geoid_height; simp only [write_vertical op v _ _ f rfl, heightShift]; rfl
  · unfold inverse_constant_geoid_height; simp only [write_vertical op v _ _ f rfl, heightShift]; rfl

/-! ## Vertical offset -/

theorem vertical_pair_vertical (s t : VerticalCRS ℝ) :
    vertical_pair (α := ℝ) (some (.Vertical s)) (some (.Vertical t)) =
      .ok (s.coordinate_system.axis, t.coordinate_system.axis) := rfl

/-- `Vertical Offset` between two vertical CRSs: the source unit step run backwards (unit to metres), the change of sign
when one axis points up and the other down, `geogoffset +dh` with parameter 8603 in metres unless it is zero, then metres
to the target unit. PROJ 9.9.1 forgets the change of sign. -/
theorem vertical_offset_steps (ps : Array (Parameter ℝ)) (s t : VerticalCRS ℝ) (f : PipelineFormatter) :
    ∃ dh : ℝ, dh = ((measure_in (α := ℝ) ps 8603).map (Measure.si_value (α := ℝ))).getD 0 ∧
    vertical_offset (α := ℝ) ps (some (.Vertical s)) (some (.Vertical t)) f =
      .ok { f with steps := (f.steps ++ ((unitTail s.coordinate_system.axis.unit).map flip).reverse
          ++ (if s.coordinate_system.axis.direction = t.coordinate_system.axis.direction then #[]
            else #[⟨"axisswap", false, #[⟨"order", "1,2,-3"⟩]⟩])
          ++ (if dh = 0 then #[] else #[⟨"geogoffset", false, #[⟨"dh", proj_number (α := ℝ) dh⟩]⟩])
          ++ unitTail t.coordinate_system.axis.unit) } := by
  refine ⟨_, rfl, ?_⟩
  unfold vertical_offset
  rw [vertical_pair_vertical]
  have inv : PipelineFormatter.stop_inversion (α := ℝ) (linear_unit_convert (α := ℝ) s.coordinate_system.axis.unit
      (PipelineFormatter.start_inversion (α := ℝ) f)) =
      { f with steps := f.steps ++ ((unitTail s.coordinate_system.axis.unit).map flip).reverse } := by
    rw [start_inversion_eq, linear_unit_convert_steps]
    exact stop_inversion_eq _ f.steps _ f.inversions rfl rfl
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  simp only [bind, Except.bind, Axis.unit', Axis.direction', inv, num_eq, z0, decide_eq_true_eq]
  generalize ((measure_in (α := ℝ) ps 8603).map (Measure.si_value (α := ℝ))).getD 0 = dh
  by_cases h : dh = 0 <;> by_cases d : s.coordinate_system.axis.direction = t.coordinate_system.axis.direction
  · simp only [h, d, ne_eq, not_true_eq_false, ↓reduceIte, linear_unit_convert_steps, Array.append_empty]; rfl
  · simp only [h, d, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Array.append_empty]
    rw [add_step_built, param_built, linear_unit_convert_steps, built_steps]
    rfl
  · simp only [h, d, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Array.append_empty]
    rw [add_step_built, number_built, linear_unit_convert_steps, built_steps]
    rfl
  · simp only [h, d, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [add_step_built _ "axisswap", param_built, built_steps, add_step_built _ "geogoffset", number_built,
      linear_unit_convert_steps, built_steps]
    rfl

/-! ## Epochs -/

/-- An epoch parameter is read in years whatever its unit: its SI value over the year of 31 556 925.445 s. -/
theorem epoch_years_si (op : Transformation ℝ) (code : ℤ) :
    epoch_years (α := ℝ) op code =
      (measure_by_code (α := ℝ) op code).map (fun m => m.si_value (α := ℝ) / 31556925.445) := by
  unfold epoch_years YEAR
  congr 1
  funext m
  simp only [num_eq, decide_eq_true_eq, Measure.unit', UnitOfMeasure.conversion_to_si, Measure.value', Measure.si_value,
    num_mul, num_div]
  split_ifs with h
  · rw [h]; field_simp
  · rfl

end ProjProofs.ExportShift
