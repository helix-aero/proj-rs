import ProjProofs.Reals
import ProjModel.Gen.projections.ob_tran.s01

/-! # `ob_tran`: where the three ways to give the pole put it -/

namespace ProjModel.Gen.projections.ob_tran

open Real ProjModel.Gen.engine

private theorem zero : (0.0 : ℝ) = 0 := by norm_num
private theorem one : (1.0 : ℝ) = 1 := by norm_num

/-- `+o_lon_1 +o_lat_1 +o_lon_2 +o_lat_2`: the pole is a quarter turn away from both points, so the great circle through them
is the equator of the new globe. The scalar product of the unit vectors is zero. -/
theorem pb_pole_two_points (params : Params) (lam1 phi1 lam2 phi2 lamp phip : ℝ)
    (ha : Params.flag (α := ℝ) params "o_alpha" = false) (hp : Params.flag (α := ℝ) params "o_lat_p" = false)
    (h1 : Params.radians params "o_lon_1" = .ok (some lam1)) (h2 : Params.radians params "o_lat_1" = .ok (some phi1))
    (h3 : Params.radians params "o_lon_2" = .ok (some lam2)) (h4 : Params.radians params "o_lat_2" = .ok (some phi2))
    (h : pole params = .ok (lamp, phip)) :
    sin phip * sin phi1 + cos phip * cos phi1 * cos (lamp - lam1) = 0 ∧
      sin phip * sin phi2 + cos phip * cos phi2 * cos (lamp - lam2) = 0 := by
  unfold pole TOL at h
  simp only [ha, hp, h1, h2, h3, h4, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false, Option.getD_some,
    num_abs, fracPi2_real, throw, throwThe, MonadExceptOf.throw] at h
  split_ifs at h with c1 c2 c3
  rw [not_or, not_lt, not_lt] at c3
  rw [gt_iff_lt, not_lt] at c1 c2
  simp only [num_atan2, num_atan, num_cos, num_sin, num_tan] at h
  have k1 : 0 < cos phi1 := cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le phi1], by linarith [le_abs_self phi1]⟩
  have k2 : 0 < cos phi2 := cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le phi2], by linarith [le_abs_self phi2]⟩
  have s1 : sin phi1 ≠ 0 := by
    intro e
    have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le phi1, pi_pos]) (by linarith [le_abs_self phi1, pi_pos])).mp e
    rw [this, abs_zero] at c3
    linarith [c3.2]
  set Y := cos phi1 * sin phi2 * cos lam1 - sin phi1 * cos phi2 * cos lam2 with hY
  set X := sin phi1 * cos phi2 * sin lam2 - cos phi1 * sin phi2 * sin lam1 with hX
  injection h with h
  injection h with e1 e2
  have hx : ‖(⟨X, Y⟩ : ℂ)‖ * cos lamp = X := by rw [← e1]; exact Complex.norm_mul_cos_arg _
  have hy : ‖(⟨X, Y⟩ : ℂ)‖ * sin lamp = Y := by rw [← e1]; exact Complex.norm_mul_sin_arg _
  rw [e1] at e2
  have ht : tan phip = -cos (lamp - lam1) / tan phi1 := by rw [← e2, tan_arctan]
  have kp : 0 < cos phip := by rw [← e2]; exact cos_arctan_pos _
  have g1 : sin phip * sin phi1 + cos phip * cos phi1 * cos (lamp - lam1) = 0 := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos] at ht
    field_simp at ht
    linear_combination ht
  refine ⟨g1, ?_⟩
  -- the two abscissae seen from the pole are in the ratio of the tangents
  have key : cos phi1 * sin phi2 * cos (lamp - lam1) = sin phi1 * cos phi2 * cos (lamp - lam2) := by
    rw [cos_sub, cos_sub]
    have : X * sin lamp = Y * cos lamp := by linear_combination (-sin lamp) * hx + cos lamp * hy
    rw [hX, hY] at this
    linear_combination -this
  have : sin phi1 * (sin phip * sin phi2 + cos phip * cos phi2 * cos (lamp - lam2)) = 0 := by
    linear_combination sin phi2 * g1 - cos phip * key
  exact (mul_eq_zero.mp this).resolve_left s1

private theorem asin_clamped_eq (v : ℝ) : asin_clamped (α := ℝ) (Rs.clampF v (-1.0) 1.0) = .ok (arcsin v) := by
  unfold asin_clamped asin_checked ONE_TOL Rs.clampF
  simp only [num_abs, num_asin, fracPi2_real, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, zero,
    one]
  rcases lt_trichotomy v (-1) with l | l | l
  · rw [ite_eq_left l, arcsin_of_le_neg_one l.le, abs_neg, abs_one]
    norm_num [Except.mapError]
  · subst l
    norm_num [Except.mapError]
  rw [ite_eq_right l.not_gt]
  rcases lt_trichotomy v 1 with r | r | r
  · rw [ite_eq_right r.not_gt, ite_eq_right (not_le.mpr (abs_lt.mpr ⟨l, r⟩))]
    rfl
  · subst r
    norm_num [Except.mapError]
  · rw [ite_eq_left r, arcsin_of_one_le r.le]
    norm_num [Except.mapError]

/-- `+o_alpha +o_lon_c +o_lat_c`: the pole is a quarter turn away from the centre, and the new equator leaves the centre at the
azimuth `alpha`: seen from the centre, the pole is at the azimuth `alpha - π/2`. `far` leaves out the azimuths that the
threshold `1e-50` of the code rounds. -/
theorem pb_pole_azimuth (params : Params) (lamc phic alpha lamp phip : ℝ)
    (ha : Params.flag (α := ℝ) params "o_alpha" = true)
    (h1 : Params.radians params "o_lon_c" = .ok (some lamc)) (h2 : Params.radians params "o_lat_c" = .ok (some phic))
    (h3 : Params.radians params "o_alpha" = .ok (some alpha))
    (far : 1.0e-50 ≤ |cos alpha| ∨ 1.0e-50 ≤ |sin alpha * sin phic| ∨ cos alpha = 0 ∧ sin alpha * sin phic = 0)
    (h : pole params = .ok (lamp, phip)) :
    sin phip * sin phic + cos phip * cos phic * cos (lamp - lamc) = 0 ∧
      cos phip * sin (lamp - lamc) = -cos alpha ∧ sin phip * cos phic - cos phip * sin phic * cos (lamp - lamc) = sin alpha := by
  have hc := asin_clamped_eq (cos phic * sin alpha)
  unfold pole TOL at h
  simp only [ha, h1, h2, h3, bind, Except.bind, pure, Except.pure, ite_true, Option.getD_some, num_abs, fracPi2_real, throw,
    throwThe, MonadExceptOf.throw, num_sin, num_cos, hc] at h
  split_ifs at h with c1
  injection h with h
  injection h with e1 e2
  have b : |cos phic * sin alpha| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_cos_le_one phic, abs_sin_le_one alpha, abs_nonneg (cos phic), abs_nonneg (sin alpha)]
  have hs : sin phip = cos phic * sin alpha := by rw [← e2]; exact sin_arcsin (abs_le.mp b).1 (abs_le.mp b).2
  have hcp : cos phip = √(1 - (cos phic * sin alpha) ^ 2) := by rw [← e2, cos_arcsin]
  have hl : lamp - lamc = Complex.arg ⟨-sin alpha * sin phic, -cos alpha⟩ := by
    rw [← e1, add_sub_cancel_left]
    unfold atan2_small
    simp only [num_abs, num_atan2, abs_neg, neg_mul]
    split_ifs with t
    · rcases far with f | f | ⟨f, g⟩
      · linarith [t.1]
      · linarith [t.2]
      · have : (⟨-(sin alpha * sin phic), -cos alpha⟩ : ℂ) = 0 := by rw [f, g]; apply Complex.ext <;> simp
        rw [this, Complex.arg_zero, zero]
    · rfl
  have hn : ‖(⟨-sin alpha * sin phic, -cos alpha⟩ : ℂ)‖ = cos phip := by
    rw [hcp, Complex.norm_def, Complex.normSq_mk]
    congr 1
    linear_combination sin alpha ^ 2 * sin_sq_add_cos_sq phic + sin_sq_add_cos_sq alpha
  have hx := Complex.norm_mul_cos_arg (⟨-sin alpha * sin phic, -cos alpha⟩ : ℂ)
  have hy := Complex.norm_mul_sin_arg (⟨-sin alpha * sin phic, -cos alpha⟩ : ℂ)
  rw [hn, ← hl] at hx hy
  dsimp only at hx hy
  refine ⟨?_, hy, ?_⟩
  · linear_combination sin phic * hs + cos phic * hx
  · linear_combination cos phic * hs - sin phic * hx + sin alpha * sin_sq_add_cos_sq phic

end ProjModel.Gen.projections.ob_tran
