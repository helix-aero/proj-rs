import ProjProofs.Core.ProjmathSeries
import ProjProofs.Core.Projmath

/-! # `projmath`: the authalic latitude, and what the series of the auxiliary latitudes can lose -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-- `q(φ)`, the area of the zone from the equator to `φ` over `π a²`, with the exact inverse hyperbolic tangent. -/
noncomputable def q (e φ : ℝ) : ℝ := (1 - e ^ 2) * (sin φ / (1 - (e * sin φ) ^ 2) + artanh (e * sin φ) / e)

/-- `authalic_q` is `q`, to `2e-21 / e`. -/
theorem authalic_q_near {e φ : ℝ} (h0 : 1e-7 ≤ e) (h1 : e < 1) : |authalic_q (sin φ) e (1 - e ^ 2) - q e φ| ≤ 2e-21 / e := by
  have he : 0 < e := by linarith [show (0 : ℝ) < 1e-7 by norm_num]
  have hs := e_sin_lt he.le h1 φ
  have hm := abs_lt.mp hs
  have hd : ¬ 1 - e * sin φ * (e * sin φ) = 0 := by nlinarith
  have hn := atanh_near hs
  unfold authalic_q q
  simp only [Id.run, pure]
  num_goal
  rw [ite_eq_left (show (1.0e-7 : ℝ) ≤ e by norm_num at h0 ⊢; exact h0), ite_eq_right hd]
  rw [show (1 - e ^ 2) * (sin φ / (1 - e * sin φ * (e * sin φ)) + Gen.projmath.atanh (e * sin φ) / e) -
      (1 - e ^ 2) * (sin φ / (1 - (e * sin φ) ^ 2) + artanh (e * sin φ) / e) =
      (1 - e ^ 2) / e * (Gen.projmath.atanh (e * sin φ) - artanh (e * sin φ)) by
    rw [← sq]; ring]
  have h2 : 0 < 1 - e ^ 2 := by nlinarith
  rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div]
  gcongr
  calc (1 - e ^ 2) * |Gen.projmath.atanh (e * sin φ) - artanh (e * sin φ)| ≤ 1 * 2e-21 := by
        gcongr; nlinarith
    _ = 2e-21 := one_mul _

/-- Equal area: `dq/dφ` is twice the area element of the ellipsoid, `2 (1 - e²) cos φ / (1 - e² sin² φ)²`. -/
theorem hasDerivAt_q {e : ℝ} (h0 : 0 < e) (h1 : e < 1) (φ : ℝ) :
    HasDerivAt (q e) (2 * (1 - e ^ 2) * cos φ / (1 - (e * sin φ) ^ 2) ^ 2) φ := by
  have hs := e_sin_lt h0.le h1 φ
  have hd : 1 - (e * sin φ) ^ 2 ≠ 0 := by
    have := (sq_lt_one_iff_abs_lt_one (e * sin φ)).mpr hs
    linarith
  have a := hasDerivAt_sin φ
  have b : HasDerivAt (fun t => e * sin t) (e * cos φ) φ := a.const_mul e
  have c := (hasDerivAt_artanh hs).comp φ b
  have d := (a.div ((b.pow 2).const_sub 1) hd).add (c.div_const e)
  refine (d.const_mul (1 - e ^ 2)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- `q` increases from pole to pole: an authalic latitude has one geographic latitude. -/
theorem q_strictMono {e : ℝ} (h0 : 0 < e) (h1 : e < 1) : StrictMonoOn (q e) (Set.Icc (-(π / 2)) (π / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_q h0 h1 x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_q h0 h1 x).deriv]
    have hs := e_sin_lt h0.le h1 x
    have hd : 0 < 1 - (e * sin x) ^ 2 := by
      have := (sq_lt_one_iff_abs_lt_one (e * sin x)).mpr hs
      linarith
    have hc := cos_pos_of_mem_Ioo hx
    have : 0 < 1 - e ^ 2 := by nlinarith
    positivity

/-- Two latitudes a series sends to `a` and `b` are apart by at most `|a - b| / (1 - Σ 2(j+1)|fⱼ|)`: it is one to one
when the sum is under `1`, and an error on one side stays an error of that size on the other. -/
theorem auxlat_expands (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) (x y : ℝ) :
    (1 - ∑ j ∈ Finset.range f.size, 2 * ((j : ℝ) + 1) * |f.getD j default|) * |x - y| ≤
      |auxlat_convert x f - auxlat_convert y f| := by
  rw [auxlat_eq x f hf, auxlat_eq y f hf]
  have key : |∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * x) -
      ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * y)| ≤
      (∑ j ∈ Finset.range f.size, 2 * ((j : ℝ) + 1) * |f.getD j default|) * |x - y| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    have h1 := abs_sin_sub_sin_le (2 * ((j : ℝ) + 1) * x) (2 * ((j : ℝ) + 1) * y)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((j : ℝ) + 1))] at h1
    calc |f.getD j default| * |sin (2 * ((j : ℝ) + 1) * x) - sin (2 * ((j : ℝ) + 1) * y)| ≤
        |f.getD j default| * (2 * ((j : ℝ) + 1) * |x - y|) := by gcongr
      _ = _ := by ring
  have h2 := abs_sub_abs_le_abs_sub (x - y) (-(∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * x) -
      ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * y)))
  rw [abs_neg, sub_neg_eq_add] at h2
  rw [show x + ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * x) -
      (y + ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * y)) = x - y +
      (∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * x) -
      ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * y)) by ring]
  linarith

end ProjModel.Gen.projmath
