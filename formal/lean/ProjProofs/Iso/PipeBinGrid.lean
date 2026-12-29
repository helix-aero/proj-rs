import ProjProofs.Core.Pipeline
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.iso19111.pipeline.s01

/-! # `iso19111::transform_export`: the affine step of a seismic bin grid -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.PipeBinGrid
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model

/-- `add_step`, then parameters: the shape of every step written here. -/
def built (f : PipelineFormatter) (name : String) (ps : List (String × String)) : PipelineFormatter :=
  { f with steps := f.steps.push ⟨name, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ }

theorem add_step_built (f : PipelineFormatter) (name : String) :
    PipelineFormatter.add_step (α := ℝ) f name = built f name [] := rfl

theorem push_built (f : PipelineFormatter) (name : String) (ps : List (String × String)) (k v : String) :
    PipelineFormatter.push_param (α := ℝ) (built f name ps) k v = built f name (ps ++ [(k, v)]) := by
  obtain ⟨st, g, inv, ou, gn, gs, z, hz, tm⟩ := f
  unfold PipelineFormatter.push_param built
  dsimp only
  set c : Step := ⟨name, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ with hc
  have e : Int.ofNat (st.push c).size - 1 = (st.size : ℤ) := by simp
  have c1 : 0 ≤ (st.size : ℤ) ∧ (st.size : ℤ) < Int.ofNat (st.push c).size := by simp
  have gi : Rs.idx (st.push c) (st.size : ℤ) = c := by simp [Rs.idx]
  have si (v : Step) : Rs.setIdx (st.push c) (st.size : ℤ) v = st.push v := by
    simp [Rs.setIdx, Array.setIfInBounds_def, Array.set_push]
  have em : (st.push c).isEmpty = false := by simp
  simp only [Id.run, em, Bool.false_eq_true, ↓reduceIte, e, if_pos c1, gi, si]
  simp [hc]

theorem param_built (f : PipelineFormatter) (name : String) (ps : List (String × String)) (k v : String) :
    PipelineFormatter.add_param (α := ℝ) (built f name ps) k v = built f name (ps ++ [(k, v)]) := push_built ..

theorem flag_built (f : PipelineFormatter) (name : String) (ps : List (String × String)) (k : String) :
    PipelineFormatter.add_flag (α := ℝ) (built f name ps) k = built f name (ps ++ [(k, "")]) := push_built ..

theorem number_built (f : PipelineFormatter) (name : String) (ps : List (String × String)) (k : String) (x : ℝ) :
    PipelineFormatter.add_number (α := ℝ) (built f name ps) k x =
      built f name (ps ++ [(k, proj_number (α := ℝ) x)]) := push_built ..

/-! ## Seismic bin grid -/

local notation "sv" => ProjModel.Gen.iso19111.transform_export.si_value (α := ℝ)

/-- A parameter in its own unit. -/
noncomputable def pv (op : Transformation ℝ) (code : ℤ) : ℝ := numeric (α := ℝ) op code (1 : ℝ)

/-- The six coefficients of the bin grid: `(xoff, s11, s12, yoff, s21, s22)`. -/
noncomputable def coefficients (op : Transformation ℝ) (code : ℤ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let si := sv op 8741 / (sv op 8737 * pv op 8738)
  let sj := sv op 8742 / (sv op 8737 * pv op 8739)
  let sign : ℝ := if code = 9666 then 1 else -1
  let s11 := sign * si * Real.cos (pv op 8740)
  let s12 := -sign * si * Real.sin (pv op 8740)
  let s21 := sj * Real.sin (pv op 8740)
  let s22 := sj * Real.cos (pv op 8740)
  (sv op 8733 - (s11 * pv op 8735 + s12 * pv op 8736), s11, s12,
    sv op 8734 - (s21 * pv op 8735 + s22 * pv op 8736), s21, s22)

/-- **The `affine` step** written for a bin grid, without CRS. -/
theorem seismic_bin_grid_step (op : Transformation ℝ) (code : ℤ) (f : PipelineFormatter)
    (h1 : sv op 8737 ≠ 0) (h2 : pv op 8738 ≠ 0) (h3 : pv op 8739 ≠ 0) :
    seismic_bin_grid (α := ℝ) op code none f = .ok (built f "affine"
      (let (xoff, s11, s12, yoff, s21, s22) := coefficients op code
       [("xoff", proj_number (α := ℝ) xoff), ("s11", proj_number (α := ℝ) s11), ("s12", proj_number (α := ℝ) s12),
        ("yoff", proj_number (α := ℝ) yoff), ("s21", proj_number (α := ℝ) s21),
        ("s22", proj_number (α := ℝ) s22)])) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  have mo : (-1.0 : ℝ) = -1 := by norm_num
  have c : METHOD_SEISMIC_BIN_GRID_I_EQ_J_PLUS_90 (α := ℝ) = 9666 := rfl
  have bad : ¬ ((Num.eq (sv op 8737) (0 : ℝ) ∨ Num.eq (numeric (α := ℝ) op 8738 (1 : ℝ)) (0 : ℝ)) ∨
      Num.eq (numeric (α := ℝ) op 8739 (1 : ℝ)) (0 : ℝ)) := by
    simp only [num_eq, not_or]; exact ⟨⟨h1, h2⟩, h3⟩
  unfold seismic_bin_grid coefficients pv
  simp only [z, o, mo, c, if_neg bad, pure_bind, add_step_built, number_built, num_sin, num_cos,
    List.nil_append, List.cons_append]
  rfl

/-- **The bin grid origin**: the step sends the projected origin (easting, northing) to the bin grid origin (I, J). -/
theorem bin_grid_origin (op : Transformation ℝ) (code : ℤ) :
    let (xoff, s11, s12, yoff, s21, s22) := coefficients op code
    xoff + s11 * pv op 8735 + s12 * pv op 8736 = sv op 8733 ∧
      yoff + s21 * pv op 8735 + s22 * pv op 8736 = sv op 8734 := by
  simp only [coefficients]
  constructor <;> ring

/-- **The step is invertible**: its determinant is plus or minus the product of the two scales, so it does not vanish
when the bin increments, the scale factor and the widths do not. -/
theorem bin_grid_det (op : Transformation ℝ) (code : ℤ) (h1 : sv op 8737 ≠ 0) (h2 : pv op 8738 ≠ 0)
    (h3 : pv op 8739 ≠ 0) (h4 : sv op 8741 ≠ 0) (h5 : sv op 8742 ≠ 0) :
    let (_, s11, s12, _, s21, s22) := coefficients op code
    s11 * s22 - s12 * s21 ≠ 0 := by
  have key : let (_, s11, s12, _, s21, s22) := coefficients op code
      s11 * s22 - s12 * s21 = (if code = 9666 then 1 else -1) *
        (sv op 8741 / (sv op 8737 * pv op 8738)) * (sv op 8742 / (sv op 8737 * pv op 8739)) := by
    simp only [coefficients]
    have := Real.sin_sq_add_cos_sq (pv op 8740)
    linear_combination ((if code = 9666 then (1 : ℝ) else -1) * (sv op 8741 / (sv op 8737 * pv op 8738)) *
      (sv op 8742 / (sv op 8737 * pv op 8739))) * this
  simp only at key ⊢
  rw [key]
  have s : (if code = 9666 then (1 : ℝ) else -1) ≠ 0 := by split <;> norm_num
  exact mul_ne_zero (mul_ne_zero s (div_ne_zero h4 (mul_ne_zero h1 h2))) (div_ne_zero h5 (mul_ne_zero h1 h3))

/-- A null scale factor or bin width is refused. -/
theorem seismic_bin_grid_refused (op : Transformation ℝ) (code : ℤ) (source : Option (Crs ℝ)) (f : PipelineFormatter)
    (h : sv op 8737 = 0 ∨ pv op 8738 = 0 ∨ pv op 8739 = 0) :
    ∃ e, seismic_bin_grid (α := ℝ) op code source f = .error e := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  have bad : (Num.eq (sv op 8737) (0 : ℝ) ∨ Num.eq (numeric (α := ℝ) op 8738 (1 : ℝ)) (0 : ℝ)) ∨
      Num.eq (numeric (α := ℝ) op 8739 (1 : ℝ)) (0 : ℝ) := by
    simp only [num_eq]
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  refine ⟨.Format "Invalid seismic bin grid operation: the scale factor of the bin grid and the bin widths must be non-zero", ?_⟩
  unfold seismic_bin_grid
  simp only [z, o, if_pos bad]
  rfl

end ProjProofs.PipeBinGrid
