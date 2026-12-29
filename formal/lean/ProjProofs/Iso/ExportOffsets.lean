import ProjProofs.Iso.PipeHelmert
import ProjProofs.Core.PipeTextInvert
import ProjModel.Gen.iso19111.transform_export.s05

/-! # `iso19111::transform_export`: geographic offsets -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.ExportOffsets
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjProofs.PipeHelmert ProjProofs.PipeInv LotC

theorem built_steps (f : PipelineFormatter) (n : String) (ps : List (String × String)) :
    built f n ps = { f with steps := f.steps ++ #[⟨n, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩] } := by
  unfold built; rw [Array.push_eq_append]

/-- The `axisswap` step of a list of axes, if any. -/
noncomputable def swapSteps (axes : Array (Axis ℝ)) : Array Step :=
  (axis_swap (α := ℝ) axes default).steps

theorem axis_swap_steps (axes : Array (Axis ℝ)) (f : PipelineFormatter) :
    axis_swap (α := ℝ) axes f = { f with steps := f.steps ++ swapSteps axes } := by
  unfold swapSteps axis_swap
  simp only [Id.run, id_pure, id_bind]
  by_cases h : Int.ofNat axes.size < 2
  · simp only [if_pos h]
    have : (default : PipelineFormatter).steps = #[] := rfl
    simp [this]
  · simp only [if_neg h]
    rcases axis_order (α := ℝ) (Rs.idx axes 0) with _ | a <;>
      rcases axis_order (α := ℝ) (Rs.idx axes 1) with _ | b <;>
      try (have : (default : PipelineFormatter).steps = #[] := rfl; simp [this]; done)
    by_cases c : a ≠ "1" ∨ b ≠ "2"
    · simp only [if_pos c]
      rw [add_step_built, param_built, built_steps, add_step_built, param_built, built_steps]
      have : (default : PipelineFormatter).steps = #[] := rfl
      simp [this]
    · simp only [if_neg c]
      have : (default : PipelineFormatter).steps = #[] := rfl
      simp [this]

/-- The parameters of the angular `unitconvert`: from radians to the unit of the first axis, heights from metres to
the unit of the third one unless the height is left out. -/
noncomputable def unitParams (first : Axis ℝ) (height : Option (Axis ℝ)) : List (String × String) :=
  [("xy_in", "rad")] ++ (if height.isSome then [("z_in", "m")] else []) ++
    [("xy_out", unit_text (α := ℝ) first.unit)] ++
    (height.toList.map fun h => ("z_out", unit_text (α := ℝ) h.unit))

/-- The steps from radians (and metres) to the units and axis order of `axes`. -/
noncomputable def angSteps (omitZ : Bool) (first : Axis ℝ) (axes : Array (Axis ℝ)) : Array Step :=
  #[⟨"unitconvert", false, ((unitParams first (if axes.size = 3 ∧ omitZ = false then axes[2]? else none)).map
    fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩] ++ swapSteps axes

theorem angular_steps (axes : Array (Axis ℝ)) (first : Axis ℝ) (h0 : axes[0]? = some first) (f : PipelineFormatter) :
    angular_unit_and_axis_swap (α := ℝ) axes f =
      .ok { f with steps := f.steps ++ angSteps (decide (f.omit_z_unit_depth > 0)) first axes } := by
  have g0 : Rs.getO axes 0 = some first := by simpa [Rs.getO] using h0
  have om : ∀ g : PipelineFormatter, g.omit_z_unit_depth = f.omit_z_unit_depth →
      PipelineFormatter.omits_z_unit_conversion (α := ℝ) g = decide (f.omit_z_unit_depth > 0) := by
    intro g hg; unfold PipelineFormatter.omits_z_unit_conversion; simp [hg]
  unfold angular_unit_and_axis_swap angSteps unitParams
  simp only [g0, add_step_built, param_built]
  rw [om (built f "unitconvert" ([] ++ [("xy_in", "rad")])) rfl]
  by_cases hz : axes.size = 3
  · have e3 : (Int.ofNat axes.size) = 3 := by rw [hz]; rfl
    have h2 : 2 < axes.size := by omega
    have g2 : Rs.getO axes 2 = some axes[2] := by simp [Rs.getO, h2]
    have g2' : axes[2]? = some axes[2] := by simp [h2]
    by_cases ho : f.omit_z_unit_depth > 0
    · simp only [e3, ho, hz, g2, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, param_built, pure_bind]
      simp [bind, Except.bind, pure, Except.pure, axis_swap_steps, built_steps, Axis.unit']
    · simp only [e3, ho, hz, g2, g2', decide_true, decide_false, Bool.not_false, Bool.and_true,
        ↓reduceIte, param_built, pure_bind, and_self]
      simp [bind, Except.bind, pure, Except.pure, axis_swap_steps, built_steps, Axis.unit']
  · have e3 : ¬ (Int.ofNat axes.size) = 3 := fun c => hz (by change (axes.size : ℤ) = 3 at c; omega)
    simp only [e3, hz, decide_false, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte, param_built]
    simp [bind, Except.bind, pure, Except.pure, axis_swap_steps, built_steps, Axis.unit']

/-- The `geogoffset` step, absent when every offset is zero. -/
noncomputable def offsetSteps (lat lon : ℝ) (h : Option ℝ) : Array Step :=
  if lat ≠ 0 ∨ lon ≠ 0 ∨ (∃ x, h = some x ∧ x ≠ 0) then
    #[⟨"geogoffset", false, (([("dlat", proj_number (α := ℝ) lat), ("dlon", proj_number (α := ℝ) lon)] ++
      h.toList.map fun x => ("dh", proj_number (α := ℝ) x)).map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩]
  else #[]

/-- The three blocks of a geographic offset: the source axes undone, the offset, the target axes. -/
noncomputable def offsetPipeline (f : PipelineFormatter) (s t : Array (Axis ℝ)) (a b : Axis ℝ) (lat lon : ℝ)
    (h : Option ℝ) : PipelineFormatter :=
  { f with steps := (f.steps ++ ((angSteps (decide (f.omit_z_unit_depth > 0)) a s).map flip).reverse
      ++ offsetSteps lat lon h ++ angSteps (decide (f.omit_z_unit_depth > 0)) b t) }

theorem inverted_source (s : Array (Axis ℝ)) (a : Axis ℝ) (h0 : s[0]? = some a) (f : PipelineFormatter) :
    ∃ g, angular_unit_and_axis_swap (α := ℝ) s (PipelineFormatter.start_inversion (α := ℝ) f) = .ok g ∧
      PipelineFormatter.stop_inversion (α := ℝ) g =
        { f with steps := f.steps ++ ((angSteps (decide (f.omit_z_unit_depth > 0)) a s).map flip).reverse } := by
  refine ⟨_, angular_steps s a h0 _, ?_⟩
  rw [start_inversion_eq]
  exact stop_inversion_eq _ f.steps _ f.inversions rfl rfl

theorem two_offsets (f : PipelineFormatter) (pre : Array Step) (lat lon : ℝ) :
    PipelineFormatter.add_number (α := ℝ) (PipelineFormatter.add_number (α := ℝ)
        (PipelineFormatter.add_step (α := ℝ) { f with steps := pre } "geogoffset") "dlat" lat) "dlon" lon =
      { f with steps := pre ++ #[⟨"geogoffset", false, #[⟨"dlat", proj_number (α := ℝ) lat⟩,
        ⟨"dlon", proj_number (α := ℝ) lon⟩]⟩] } := by
  rw [add_step_built, number_built, number_built, built_steps]; rfl

theorem three_offsets (f : PipelineFormatter) (pre : Array Step) (lat lon dh : ℝ) :
    PipelineFormatter.add_number (α := ℝ) (PipelineFormatter.add_number (α := ℝ) (PipelineFormatter.add_number (α := ℝ)
        (PipelineFormatter.add_step (α := ℝ) { f with steps := pre } "geogoffset") "dlat" lat) "dlon" lon) "dh" dh =
      { f with steps := pre ++ #[⟨"geogoffset", false, #[⟨"dlat", proj_number (α := ℝ) lat⟩,
        ⟨"dlon", proj_number (α := ℝ) lon⟩, ⟨"dh", proj_number (α := ℝ) dh⟩]⟩] } := by
  rw [add_step_built, number_built, number_built, number_built, built_steps]; rfl

/-- `Geographic2D offsets`, `Geographic3D offsets`, `Geographic2D with Height Offsets` between two geographic CRSs:
`dlat`, `dlon` are parameters 8601, 8602 in arc-seconds, `dh` (metres) is 8603 for the 3D method and 8604 for the
2D with height one, absent otherwise. -/
theorem geographic_offset_steps (op : Transformation ℝ) (code : ℤ) (s t : GeographicCRS ℝ) (a b : Axis ℝ)
    (ha : s.coordinate_system.axes[0]? = some a) (hb : t.coordinate_system.axes[0]? = some b)
    (f : PipelineFormatter) :
    geographic_offset (α := ℝ) op code (some (.Geographic s)) (some (.Geographic t)) f =
      .ok (offsetPipeline f s.coordinate_system.axes t.coordinate_system.axes a b
        (si_value (α := ℝ) op 8601 / ARC_SECOND) (si_value (α := ℝ) op 8602 / ARC_SECOND)
        (if code = 9660 then some (si_value (α := ℝ) op 8603)
         else if code = 9618 then some (si_value (α := ℝ) op 8604) else none)) := by
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  have c3 : METHOD_GEOGRAPHIC3D_OFFSETS (α := ℝ) = 9660 := rfl
  have c2 : METHOD_GEOGRAPHIC2D_WITH_HEIGHT_OFFSETS (α := ℝ) = 9618 := rfl
  have src : (some (Crs.Geographic s)).bind (if code = 9660 then geographic_or_bound_base (α := ℝ)
      else extract_geographic (α := ℝ)) = some s := by split_ifs <;> rfl
  have tgt : (some (Crs.Geographic t)).bind (if code = 9660 then geographic_or_bound_base (α := ℝ)
      else extract_geographic (α := ℝ)) = some t := by split_ifs <;> rfl
  obtain ⟨g, hg, hstop⟩ := inverted_source s.coordinate_system.axes a ha f
  unfold geographic_offset offsetPipeline offsetSteps numeric
  simp only [c3, c2, src, tgt, Rs.okOr, bind, Except.bind, GeographicCRS.coordinate_system', EllipsoidalCS.axes',
    hg, hstop, num_eq, z0, num_div]
  generalize si_value (α := ℝ) op 8601 / ARC_SECOND = lat
  generalize si_value (α := ℝ) op 8602 / ARC_SECOND = lon
  have hh : (Option.map (fun c => si_value (α := ℝ) op c)
      (if code = 9660 then some 8603 else if code = 9618 then some 8604 else none)) =
      (if code = 9660 then some (si_value (α := ℝ) op 8603)
       else if code = 9618 then some (si_value (α := ℝ) op 8604) else none) := by
    split_ifs <;> rfl
  rw [hh]
  generalize (if code = 9660 then some (si_value (α := ℝ) op 8603)
       else if code = 9618 then some (si_value (α := ℝ) op 8604) else none) = h
  have fin : ∀ pre : Array Step, angular_unit_and_axis_swap (α := ℝ) t.coordinate_system.axes
      { f with steps := pre } =
      .ok { f with steps := pre ++ angSteps (decide (f.omit_z_unit_depth > 0)) b t.coordinate_system.axes } :=
    fun pre => angular_steps _ b hb _
  have cond : ((¬lat = 0 ∨ ¬lon = 0) ∨ (Option.map (fun x : ℝ => decide ¬x = 0) h).getD false = true) ↔
      (lat ≠ 0 ∨ lon ≠ 0 ∨ ∃ x, h = some x ∧ x ≠ 0) := by
    cases h <;> simp [or_assoc]
  by_cases c : lat ≠ 0 ∨ lon ≠ 0 ∨ ∃ x, h = some x ∧ x ≠ 0
  · simp only [if_pos (cond.mpr c), if_pos c]
    cases h with
    | none => simp only [two_offsets, fin, pure, Except.pure, Except.map]; rfl
    | some x => simp only [three_offsets, fin, pure, Except.pure, Except.map]; rfl
  · simp only [if_neg (mt cond.mp c), if_neg c, fin, pure, Except.pure, Except.map, Array.append_empty]

/-- The offsets of a conversion (`Geographic2D offsets` 9619, `Geographic3D offsets` 9660), for any endpoints whose
axes `offset_axes` returns (a `partial` function, so its answer is assumed): `dlat`, `dlon` in arc-seconds, `dh`
(8603) only for the 3D method. -/
theorem geographic_offsets_steps (conv : Conversion ℝ) (source target : Crs ℝ) (s t : Array (Axis ℝ)) (a b : Axis ℝ)
    (hs : ∀ m, offset_axes (α := ℝ) source m = .ok s) (ht : ∀ m, offset_axes (α := ℝ) target m = .ok t)
    (ha : s[0]? = some a) (hb : t[0]? = some b) (f : PipelineFormatter) :
    geographic_offsets (α := ℝ) conv source target f =
      .ok (offsetPipeline f s t a b
        (parameter_si (α := ℝ) conv 8601 / ARC_SECOND) (parameter_si (α := ℝ) conv 8602 / ARC_SECOND)
        (if conversion_method_code (α := ℝ) conv = 9660 then some (parameter_si (α := ℝ) conv 8603) else none)) := by
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  have c3 : METHOD_GEOGRAPHIC3D_OFFSETS (α := ℝ) = 9660 := rfl
  obtain ⟨g, hg, hstop⟩ := inverted_source s a ha f
  unfold geographic_offsets offsetPipeline offsetSteps parameter_numeric
  simp only [c3, hs, ht, bind, Except.bind, hg, hstop, num_eq, z0, num_div, decide_eq_true_eq]
  generalize parameter_si (α := ℝ) conv 8601 / ARC_SECOND = lat
  generalize parameter_si (α := ℝ) conv 8602 / ARC_SECOND = lon
  generalize parameter_si (α := ℝ) conv 8603 = dh
  have fin : ∀ pre : Array Step, angular_unit_and_axis_swap (α := ℝ) t { f with steps := pre } =
      .ok { f with steps := pre ++ angSteps (decide (f.omit_z_unit_depth > 0)) b t } :=
    fun pre => angular_steps _ b hb _
  by_cases d : conversion_method_code (α := ℝ) conv = 9660
  · simp only [if_pos d]
    by_cases c : lat ≠ 0 ∨ lon ≠ 0 ∨ ∃ x, some dh = some x ∧ x ≠ 0
    · have c' : (¬lat = 0 ∨ ¬lon = 0) ∨ ¬dh = 0 := by simpa [or_assoc] using c
      simp only [if_pos c', if_pos c, three_offsets, fin, pure, Except.pure, Except.map]
      rfl
    · have c' : ¬((¬lat = 0 ∨ ¬lon = 0) ∨ ¬dh = 0) := by simpa [or_assoc] using c
      simp only [if_neg c', if_neg c, fin, pure, Except.pure, Except.map, Array.append_empty]
  · simp only [if_neg d, not_true_eq_false, or_false]
    by_cases c : lat ≠ 0 ∨ lon ≠ 0 ∨ ∃ x : ℝ, (none : Option ℝ) = some x ∧ x ≠ 0
    · have c' : ¬lat = 0 ∨ ¬lon = 0 := by simpa using c
      simp only [if_pos c', if_pos c, two_offsets, fin, pure, Except.pure, Except.map]
      rfl
    · have c' : ¬(¬lat = 0 ∨ ¬lon = 0) := by simpa using c
      simp only [if_neg c', if_neg c, fin, pure, Except.pure, Except.map, Array.append_empty]

end ProjProofs.ExportOffsets
