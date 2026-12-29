import ProjProofs.Iso.PipeHelmert
import ProjProofs.Core.UnitsCreate

/-! # `iso19111::transform_export`: the vertical unit steps mean the factor asked for -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.ExportUnits
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjModel.Gen.projections.conversions ProjProofs.PipeHelmert LotC

theorem name_sound (x : ℝ) (s : String) (h : proj_linear_name (α := ℝ) x = some s) :
    ∃ u ∈ named_units (α := ℝ), u.linear = true ∧ u.id' = s ∧ |u.factor - x| < 1 / 10000000000 * |x| := by
  have e : (1.0e-10 : ℝ) = 1 / 10000000000 := by norm_num
  rw [← e]
  exact ProjModel.Gen.projections.conversions.linear_proj_unit_sound x s h

theorem metre_mem : ∃ m ∈ named_units (α := ℝ), m.id' = "m" ∧ m.factor = 1 := by
  refine ⟨⟨"m", 1.0, true, .Whatever⟩, by simp [named_units], rfl, by norm_num⟩

theorem ft_mem : ∃ a ∈ named_units (α := ℝ), a.id' = "ft" ∧ a.factor = FOOT := by
  refine ⟨⟨"ft", 0.3048, true, .Whatever⟩, by simp [named_units], rfl, rfl⟩

theorem usft_mem : ∃ a ∈ named_units (α := ℝ), a.id' = "us-ft" ∧ a.factor = 1200 / 3937 := by
  refine ⟨⟨"us-ft", 1200.0 / 3937.0, true, .Whatever⟩, by simp [named_units], rfl, by norm_num⟩

/-- The step written for a vertical unit factor multiplies heights by that factor, within `2e-10` relative: either
nothing (the factor is 1), a `unitconvert` between two units of the table whose ratio is the factor, or the `affine`
step carrying the factor itself. -/
theorem export_vertical_unit_factor_means (x : ℝ) (f : PipelineFormatter) :
    (export_vertical_unit_factor (α := ℝ) x f = f ∧ |1 - x| ≤ 2 / 10000000000 * |x|) ∨
    (∃ a ∈ named_units (α := ℝ), ∃ b ∈ named_units (α := ℝ),
      export_vertical_unit_factor (α := ℝ) x f = built f "unitconvert" [("z_in", a.id'), ("z_out", b.id')] ∧
      |a.factor / b.factor - x| ≤ 2 / 10000000000 * |x|) ∨
    export_vertical_unit_factor (α := ℝ) x f = built f "affine" [("s33", proj_number (α := ℝ) x)] := by
  obtain ⟨m, hm, mi, mf⟩ := metre_mem
  have h0 := abs_nonneg x
  unfold export_vertical_unit_factor
  simp only [Id.run, id_pure, id_bind, num_abs, num_sub, num_div, one_lit, num_eq, zero_lit]
  by_cases hF : proj_linear_name (α := ℝ) x = some "m"
  · left
    refine ⟨by simp [hF], ?_⟩
    obtain ⟨u, hu, _, hid, hc⟩ := name_sound x "m" hF
    have u1 : u.factor = 1 := by
      simp [named_units] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp at hid; done) | norm_num
    rw [u1] at hc; linarith
  · rcases hf : proj_linear_name (α := ℝ) x with _ | from'
    · have hf' := hf
      rw [hf] at hF
      by_cases hx : x = 0
      · right; right
        subst hx
        have c1 : ¬ (|(0 : ℝ) - FOOT / US_FOOT| < 1.0e-10) := by
          unfold FOOT US_FOOT; rw [abs_lt]; push Not; intro h; norm_num at h
        have c2 : ¬ (|(0 : ℝ) - US_FOOT / FOOT| < 1.0e-10) := by
          unfold FOOT US_FOOT; rw [abs_lt]; push Not; intro h; norm_num at h
        rw [if_neg (by simp), if_neg c1, if_neg c2]
        simp [add_step_built, number_built]
      · have ax : 0 < |x| := abs_pos.mpr hx
        rcases hr : proj_linear_name (α := ℝ) (1 / x) with _ | to'
        · by_cases c1 : |x - FOOT / US_FOOT| < 1.0e-10
          · right; left
            obtain ⟨a, ha, ai, af⟩ := ft_mem
            obtain ⟨b, hb, bi, bf⟩ := usft_mem
            refine ⟨a, ha, b, hb, ?_, ?_⟩
            · simp [hx, hr, c1, add_step_built, param_built, ai, bi]
            · have e1 : (1.0e-10 : ℝ) = 1 / 10000000000 := by norm_num
              have v : |FOOT / US_FOOT - a.factor / b.factor| < 1 / 10 ^ 15 := by
                rw [af, bf]; unfold FOOT US_FOOT; rw [abs_lt]; constructor <;> norm_num
              have big : (99 : ℝ) / 100 ≤ FOOT / US_FOOT := by unfold FOOT US_FOOT; norm_num
              rw [e1] at c1
              have := abs_lt.mp c1
              have := abs_lt.mp v
              have : (98 : ℝ) / 100 ≤ |x| := le_trans (by linarith) (le_abs_self x)
              rw [abs_le]; constructor <;> linarith
          · by_cases c2 : |x - US_FOOT / FOOT| < 1.0e-10
            · right; left
              obtain ⟨a, ha, ai, af⟩ := usft_mem
              obtain ⟨b, hb, bi, bf⟩ := ft_mem
              refine ⟨a, ha, b, hb, ?_, ?_⟩
              · simp [hx, hr, c1, c2, add_step_built, param_built, ai, bi]
              · have e1 : (1.0e-10 : ℝ) = 1 / 10000000000 := by norm_num
                have v : |US_FOOT / FOOT - a.factor / b.factor| < 1 / 10 ^ 15 := by
                  rw [af, bf]; unfold FOOT US_FOOT; rw [abs_lt]; constructor <;> norm_num
                have big : (99 : ℝ) / 100 ≤ US_FOOT / FOOT := by unfold FOOT US_FOOT; norm_num
                rw [e1] at c2
                have := abs_lt.mp c2
                have := abs_lt.mp v
                have : (98 : ℝ) / 100 ≤ |x| := le_trans (by linarith) (le_abs_self x)
                rw [abs_le]; constructor <;> linarith
            · right; right
              simp [hx, hr, c1, c2, add_step_built]
              exact number_built ..
        · right; left
          obtain ⟨b, hb, _, bi, bc⟩ := name_sound _ _ hr
          refine ⟨m, hm, b, hb, ?_, ?_⟩
          · simp [hx, hr, add_step_built, param_built, mi, bi]
          · rw [mf]
            have hb0 : b.factor * x = 1 + (b.factor - 1 / x) * x := by field_simp; ring
            set d := (b.factor - 1 / x) * x with hd
            have dlt : |d| < 1 / 10000000000 := by
              rw [hd, abs_mul]
              have := mul_lt_mul_of_pos_right bc ax
              rwa [abs_div, abs_one, mul_assoc, one_div_mul_cancel ax.ne', mul_one] at this
            have := abs_lt.mp dlt
            have p : 0 < 1 + d := by linarith
            have bne : b.factor ≠ 0 := fun h => by rw [h] at hb0; simp at hb0; linarith
            have : 1 / b.factor - x = -(d / (1 + d)) * x := by
              have : b.factor = (1 + d) / x := by rw [← hb0]; field_simp
              rw [this]; field_simp; ring
            rw [this, abs_mul, abs_neg]
            refine mul_le_mul_of_nonneg_right ?_ h0
            rw [abs_div, abs_of_pos p, div_le_iff₀ p]
            linarith
    · right; left
      obtain ⟨a, ha, _, ai, ac⟩ := name_sound _ _ hf
      have hf1 : from' ≠ "m" := fun h => hF (by rw [hf, h])
      refine ⟨a, ha, m, hm, ?_, ?_⟩
      · simp [hf1, add_step_built, param_built, ai, mi]
      · rw [mf, div_one]; linarith

end ProjProofs.ExportUnits
