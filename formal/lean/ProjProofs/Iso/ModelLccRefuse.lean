import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.convmethod.s04

/-! # `iso19111::convmethod`: exactly which Lambert conversions are refused -/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace ProjModel.Gen.iso19111.convmethod

open LotC Gen.iso19111.model

theorem build_lcc2_some (a b c d e f : ParameterValue ℝ) : (build (α := ℝ) 9802 #[a, b, c, d, e, f]).isSome = true := by rfl

theorem build_lcc1_some (a b c d e : ParameterValue ℝ) : (build (α := ℝ) 9801 #[a, b, c, d, e]).isSome = true := by rfl

/-- 1SP to 2SP is refused for an origin at a pole or beyond, a scale outside `(0, 1 + 1e-10]`, or an origin on the
equator (no cone), and for nothing else. -/
theorem lcc_1sp_to_2sp_refused (c : Conversion ℝ) (e2 a : ℝ) :
    lcc_1sp_to_2sp c e2 a = none ↔
      ¬ (|(measure c 8801 degree).si_value| < Real.pi / 2 ∧ (0 < si c 8805 ∧ si c 8805 ≤ 1 + 1e-10) ∧
        1e-10 ≤ |Real.sin (measure c 8801 degree).si_value|) := by
  have l : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  have s : ∀ x : Option (Conversion ℝ), x.isSome = true → x ≠ none := by
    intro x h e; rw [e] at h; cases h
  unfold lcc_1sp_to_2sp
  simp only [id_run, id_pure, LATITUDE_NATURAL_ORIGIN, SCALE_FACTOR, LCC_2SP, num_abs, num_lt, fracPi2_real, num_gt, num_le,
    num_add, num_sub, num_sin, num_ofScientific, l, z, o]
  generalize (measure c 8801 degree).si_value = p
  generalize si c 8805 = k
  by_cases h1 : |p| < Real.pi / 2
  swap
  · rw [if_pos h1]; exact iff_of_true rfl (fun h => h1 h.1)
  rw [if_neg (not_not.mpr h1)]
  by_cases h2 : 0 < k ∧ k ≤ 1 + 1e-10
  swap
  · rw [if_pos h2]; exact iff_of_true rfl (fun h => h2 h.2.1)
  rw [if_neg (not_not.mpr h2)]
  by_cases h3 : |Real.sin p| < 1e-10
  · rw [if_pos h3]; exact iff_of_true rfl (fun h => not_lt.mpr h.2.2 h3)
  rw [if_neg h3]
  refine iff_of_false ?_ (not_not.mpr ⟨h1, h2, not_lt.mp h3⟩)
  split_ifs
  all_goals first
    | exact s _ (build_lcc2_some _ _ _ _ _ _)

/-- 2SP to 1SP is refused for a latitude of false origin or a standard parallel at a pole or beyond, or for a cone constant
under `1e-10` (parallels symmetric about the equator), and for nothing else. -/
theorem lcc_2sp_to_1sp_refused (c : Conversion ℝ) (e2 a : ℝ) :
    lcc_2sp_to_1sp c e2 a = none ↔
      let p1 := si c 8823
      let p2 := si c 8824
      let d := Real.log (Gen.projmath.tsfn p1 (Real.sin p1) (√e2)) - Real.log (Gen.projmath.tsfn p2 (Real.sin p2) (√e2))
      let n := if |d| < 1e-10 then Real.sin p1
        else (Real.log (Gen.projmath.msfn (Real.sin p1) (Real.cos p1) e2)
          - Real.log (Gen.projmath.msfn (Real.sin p2) (Real.cos p2) e2)) / d
      ¬ (|(measure c 8821 degree).si_value| < Real.pi / 2 ∧ |p1| < Real.pi / 2 ∧ |p2| < Real.pi / 2 ∧ 1e-10 ≤ |n|) := by
  have l : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  have s : ∀ x : Option (Conversion ℝ), x.isSome = true → x ≠ none := by
    intro x h e; rw [e] at h; cases h
  extract_lets p1 p2 d n
  unfold lcc_2sp_to_1sp
  simp only [id_run, id_pure, LATITUDE_FALSE_ORIGIN, LATITUDE_1ST_STD_PARALLEL, LATITUDE_2ND_STD_PARALLEL, LCC_1SP, num_abs,
    num_lt, fracPi2_real, num_sin, num_cos, num_sqrt, num_ln, num_sub, num_div, num_ofScientific, l]
  generalize (measure c 8821 degree).si_value = pf
  by_cases h1 : |pf| < Real.pi / 2 ∧ |p1| < Real.pi / 2 ∧ |p2| < Real.pi / 2
  swap
  · rw [if_pos (by simp only [← not_and_or, and_assoc]; exact h1)]
    exact iff_of_true rfl (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩)
  rw [if_neg (by simp only [← not_and_or, and_assoc]; exact not_not.mpr h1)]
  change (if |n| < 1e-10 then (none : Option (Conversion ℝ)) else _) = none ↔ _
  by_cases h3 : |n| < 1e-10
  · rw [if_pos h3]; exact iff_of_true rfl (fun h => not_lt.mpr h.2.2.2 h3)
  rw [if_neg h3]
  exact iff_of_false (s _ (build_lcc1_some _ _ _ _ _)) (not_not.mpr ⟨h1.1, h1.2.1, h1.2.2, not_lt.mp h3⟩)

end ProjModel.Gen.iso19111.convmethod
