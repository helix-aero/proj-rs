import ProjProofs.LemmasB
import ProjModel.Gen.projections.krovak.s00
import ProjModel.Gen.projections.ortho.s00
import ProjModel.Gen.projections.mod_ster.s01

/-! # Small pieces of `krovak`, `ortho` and `mod_ster` -/

namespace ProjModel.Gen.projections

open Real LemmasB

/-- `clamp_asin` is the arcsine clamped to `[-1, 1]` (Mathlib's `arcsin`). -/
theorem ortho.clamp_asin_eq (v : ℝ) : ortho.clamp_asin v = arcsin v := by
  unfold ortho.clamp_asin
  num_goal
  try simp only [show (1.0 : ℝ) = 1 by norm_num, show (0.0 : ℝ) = 0 by norm_num, fracPi2_real]
  by_cases h : |v| ≥ 1
  · rw [if_pos h]
    by_cases hv : v < 0
    · rw [if_pos hv, arcsin_of_le_neg_one]
      rw [abs_of_neg hv] at h
      linarith
    · rw [if_neg hv, arcsin_of_one_le]
      rwa [abs_of_nonneg (not_lt.mp hv)] at h
  · rw [if_neg h]

/-- `mod_ster::aasin` refuses exactly beyond `ONE_TOL`; otherwise it is the clamped arcsine. -/
theorem mod_ster.aasin_eq (v : ℝ) :
    mod_ster.aasin v =
      if |v| > mod_ster.ONE_TOL then .error Gen.engine.TransformError.OutsideDomain else .ok (arcsin v) := by
  have tol : (1 : ℝ) < mod_ster.ONE_TOL := by
    unfold mod_ster.ONE_TOL
    show (1 : ℝ) < 1.00000000000001
    norm_num
  unfold mod_ster.aasin
  num_goal
  try simp only [show (1.0 : ℝ) = 1 by norm_num, show (0.0 : ℝ) = 0 by norm_num, fracPi2_real, bind, Except.bind, pure,
    Except.pure]
  by_cases h : |v| ≥ 1
  · simp only [if_pos h]
    by_cases hb : |v| > mod_ster.ONE_TOL
    · simp only [if_pos hb]
    · simp only [if_neg hb]
      by_cases hv : v < 0
      · rw [if_pos hv, arcsin_of_le_neg_one]
        rw [abs_of_neg hv] at h
        linarith
      · rw [if_neg hv, arcsin_of_one_le]
        rwa [abs_of_nonneg (not_lt.mp hv)] at h
  · have hb : ¬ |v| > mod_ster.ONE_TOL := by
      push Not at h ⊢
      linarith
    simp only [if_neg h, if_neg hb]

/-- The Křovák correction is a complex polynomial in `z = xr + i yr`: degree 3 in the usual way, while the degree 4 term
`(C9 + i C10) z⁴` enters with its real and imaginary parts exchanged, as in EPSG method 1042. -/
theorem krovak.correction_complex (xr yr : ℝ) :
    let z : ℂ := ⟨xr, yr⟩
    let p : ℂ := ⟨krovak.C1, krovak.C2⟩ + ⟨krovak.C3, krovak.C4⟩ * z + ⟨krovak.C5, krovak.C6⟩ * z ^ 2 +
      ⟨krovak.C7, krovak.C8⟩ * z ^ 3
    let q : ℂ := ⟨krovak.C9, krovak.C10⟩ * z ^ 4
    krovak.correction xr yr = (p.re + q.im, p.im + q.re) := by
  intro z p q
  unfold krovak.correction
  num_goal
  simp only [p, q, z, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    show (2.0 : ℝ) = 2 by norm_num, show (3.0 : ℝ) = 3 by norm_num, show (4.0 : ℝ) = 4 by norm_num,
    show (6.0 : ℝ) = 6 by norm_num, Prod.mk.injEq]
  constructor <;> ring

end ProjModel.Gen.projections
