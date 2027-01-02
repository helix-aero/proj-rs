import ProjProofs.LemmasA
import ProjModel.Gen.projections.sphere_ops.s01

/-! # `sphere_ops`: `eqearth` on the sphere -/

namespace ProjModel.Gen.projections.sphere_ops

open Real ProjModel.LotA

theorem sqrt3_sq : √(3 : ℝ) * √3 = 3 := mul_self_sqrt (by norm_num)
theorem sqrt3_pos : 0 < √(3 : ℝ) := sqrt_pos.mpr (by norm_num)
theorem sqrt3_lt : √(3 : ℝ) < 1.7321 := by
  rw [sqrt_lt' (by norm_num)]; norm_num

/-- The ordinate as a function of the parametric angle `t`, its slope and its curvature. -/
noncomputable def F (t : ℝ) : ℝ := t * (A1 + A2 * (t * t) + t * t * (t * t) * (t * t) * (A3 + A4 * (t * t)))
noncomputable def F' (t : ℝ) : ℝ := A1 + 3 * A2 * (t * t) + t * t * (t * t) * (t * t) * (7.0 * A3 + 9.0 * A4 * (t * t))
noncomputable def F'' (t : ℝ) : ℝ := -0.486636 * t + 0.037506 * t ^ 5 + 0.273312 * t ^ 7

theorem hasDerivAt_F (t : ℝ) : HasDerivAt F (F' t) t := by
  have : F = fun t : ℝ => 1.340264 * t + -0.081106 * t ^ 3 + 0.000893 * t ^ 7 + 0.003796 * t ^ 9 := by
    funext t; unfold F A1 A2 A3 A4; norm_num; ring
  rw [this]
  refine ((((hasDerivAt_id t).const_mul 1.340264).add ((hasDerivAt_pow 3 t).const_mul (-0.081106))).add
    ((hasDerivAt_pow 7 t).const_mul 0.000893) |>.add ((hasDerivAt_pow 9 t).const_mul 0.003796)).congr_deriv ?_
  unfold F' A1 A2 A3 A4; norm_num; ring

theorem hasDerivAt_F' (t : ℝ) : HasDerivAt F' (F'' t) t := by
  have : F' = fun t : ℝ => 1.340264 + -0.243318 * t ^ 2 + 0.006251 * t ^ 6 + 0.034164 * t ^ 8 := by
    funext t; unfold F' A1 A2 A3 A4; norm_num; ring
  rw [this]
  refine ((((hasDerivAt_pow 2 t).const_mul (-0.243318)).const_add 1.340264).add
    ((hasDerivAt_pow 6 t).const_mul 0.006251) |>.add ((hasDerivAt_pow 8 t).const_mul 0.034164)).congr_deriv ?_
  unfold F''; norm_num; ring

theorem slope {t : ℝ} (h : |t| ≤ 1.4) : 0.86 ≤ F' t := by
  have h1 : t ^ 2 ≤ 1.96 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
  have h0 := sq_nonneg t
  have e : F' t = 1.340264 - 0.243318 * t ^ 2 + (t ^ 2) ^ 3 * (0.006251 + 0.034164 * t ^ 2) := by
    unfold F' A1 A2 A3 A4; norm_num; ring
  rw [e]
  have : 0 ≤ (t ^ 2) ^ 3 * (0.006251 + 0.034164 * t ^ 2) := by positivity
  norm_num at h1 this ⊢; linarith

theorem curvature {t : ℝ} (h : |t| ≤ 1.4) : |F'' t| ≤ 5 := by
  have p : ∀ n : ℕ, |t ^ n| ≤ 1.4 ^ n := fun n => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n
  have h1 := abs_le.mp h; have h5 := abs_le.mp (p 5); have h7 := abs_le.mp (p 7)
  unfold F''
  norm_num at h1 h5 h7 ⊢
  rw [abs_le]; constructor <;> linarith

theorem forward_sphere (self : EqEarth ℝ) (lam phi : ℝ) (hs : self.authalic = .Sphere) :
    EqEarth.forward self lam phi = .ok (lam * cos (arcsin (√3 / 2 * sin phi)) / (√3 / 2 * F' (arcsin (√3 / 2 * sin phi))) * self.rqda,
      F (arcsin (√3 / 2 * sin phi)) * self.rqda) := by
  unfold EqEarth.forward equal_earth_m
  simp only [hs, num_sin, num_asin, num_cos, num_sqrt, lit2, lit3, pure_ok]
  rfl

theorem sin_arcsin_eq_max_min (v : ℝ) : sin (arcsin v) = max (-1) (min 1 v) := by
  rcases le_total 1 v with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by norm_num), arcsin_of_one_le h1, sin_pi_div_two]
  · rw [min_eq_right h1]
    rcases le_total v (-1) with h2 | h2
    · rw [max_eq_left h2, arcsin_of_le_neg_one h2, sin_neg, sin_pi_div_two]
    · rw [max_eq_right h2, sin_arcsin h2 h1]

theorem abs_param (phi : ℝ) : |√3 / 2 * sin phi| < 0.8661 := by
  have h1 := abs_sin_le_one phi
  have h2 := sqrt3_lt
  have h3 := sqrt3_pos
  rw [abs_mul, abs_of_pos (by positivity)]
  norm_num at h2 ⊢; nlinarith [abs_nonneg (sin phi)]

theorem param_angle (phi : ℝ) : |arcsin (√3 / 2 * sin phi)| ≤ 1.0473 := by
  have hp := pi_lt_d4
  have h0 := pi_pos
  have h3 := sqrt3_pos
  have h1 : |√3 / 2 * sin phi| ≤ √3 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one phi)
  have h1 := abs_le.mp h1
  have e : arcsin (√3 / 2) = π / 3 := by
    rw [← sin_pi_div_three]; exact arcsin_sin (by linarith) (by linarith)
  have h2 := monotone_arcsin h1.1
  have h4 := monotone_arcsin h1.2
  rw [arcsin_neg, e] at h2
  rw [e] at h4
  norm_num at hp ⊢
  rw [abs_le]; constructor <;> linarith

/-- On the sphere the projection keeps areas exactly, up to the poles. -/
theorem EqEarth.area (self : EqEarth ℝ) (lam phi : ℝ) (hs : self.authalic = .Sphere) :
    AreaScale (EqEarth.forward self) lam phi (self.rqda ^ 2) := by
  have ha := abs_lt.mp ((abs_param phi).trans (by norm_num : (0.8661 : ℝ) < 1))
  have hd : HasDerivAt (fun p => √3 / 2 * sin p) (√3 / 2 * cos phi) phi := (hasDerivAt_sin phi).const_mul _
  have ht := (hasDerivAt_arcsin ha.1.ne' ha.2.ne).comp phi hd
  have h3 := sqrt3_pos
  have hc : 0 < cos (arcsin (√3 / 2 * sin phi)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr ha.1, arcsin_lt_pi_div_two.mpr ha.2⟩
  have hb := (param_angle phi).trans (by norm_num : (1.0473 : ℝ) ≤ 1.4)
  have hF := (by norm_num : (0 : ℝ) < 0.86).trans_le (slope hb)
  have hne : √3 / 2 * F' (arcsin (√3 / 2 * sin phi)) ≠ 0 := by positivity
  refine .of_pseudo (g := fun p => cos (arcsin (√3 / 2 * sin p)) / (√3 / 2 * F' (arcsin (√3 / 2 * sin p))) * self.rqda)
    (h := fun p => F (arcsin (√3 / 2 * sin p)) * self.rqda) (fun l => .of_forall fun p => ?_)
    ((ht.cos.div (((hasDerivAt_F' _).comp phi ht).const_mul _) hne).mul_const _) (((hasDerivAt_F _).comp phi ht).mul_const _) ?_
  · rw [forward_sphere self l p hs]; congr 2; ring
  · have e : √(1 - (√3 / 2 * sin phi) ^ 2) = cos (arcsin (√3 / 2 * sin phi)) := (cos_arcsin _).symm
    simp only [Function.comp_apply, e]
    generalize cos (arcsin (√3 / 2 * sin phi)) = c at *
    generalize F' (arcsin (√3 / 2 * sin phi)) = f at *
    field_simp

/-- The inverse iterates at most twelve times. With `yc` the parametric angle it settles on, an answer inside the map is
the right latitude; near the pole an error on a sine costs its square root. -/
theorem EqEarth.round_trip (self : EqEarth ℝ) (lam phi x y lam' phi' : ℝ) (hs : self.authalic = .Sphere) (hr : self.rqda = 1)
    (h : |phi| ≤ π / 2) (ok : EqEarth.forward self lam phi = .ok (x, y)) (hy : |y| ≤ MAX_Y)
    (inv : EqEarth.inverse self x y = .ok (lam', phi')) :
    ∃ yc, sin phi' = max (-1) (min 1 (sin yc / (√3 / 2))) ∧
      (|yc| ≤ 1.39 → |phi' - phi| ≤ 1e-10 ∧ (|sin phi| ≤ 0.865 → |phi' - phi| ≤ 2e-21)) := by
  rw [forward_sphere self lam phi hs, hr, mul_one, mul_one] at ok
  cases ok
  set t := arcsin (√3 / 2 * sin phi) with ht
  have hy' := abs_le.mp hy
  unfold EqEarth.inverse equal_earth_m MAX_ITER EPS at inv
  simp only [hs, hr, div_one, not_lt.mpr hy'.1, not_lt.mpr hy'.2, ite_false, num_abs, num_sqrt, num_sin, num_cos, num_asin, lit2, lit3,
    pure_ok, throw_error, Bool.false_eq_true] at inv
  generalize hm : (forIn (Rs.rangeI 0 12) _ _ : Except Gen.engine.TransformError _) = m at inv
  match m with
  | .error e => cases inv
  | .ok (r, false) => cases inv
  | .ok (r, true) =>
    obtain ⟨z, -, e, hz⟩ := flag_loop (Rs.rangeI 0 12) (fun z => (F z - F t) / F' z) (tol := 1.0e-11)
      (fun a s => rfl) hm rfl (I := Set.univ) trivial (fun _ _ => trivial)
    simp only [ok_bind, not_true_eq_false, ite_false] at inv
    cases inv
    have h3 := sqrt3_pos
    refine ⟨r, ?_, fun hrb => ?_⟩
    · rw [sin_arcsin_eq_max_min]
    have hpa := param_angle phi
    have h1 := newton_answer hasDerivAt_F hasDerivAt_F' (B := 1.4) (by norm_num) (fun z => slope) (fun z => curvature)
      (by norm_num at hrb ⊢; linarith) (hpa.trans (by norm_num)) e hz
    have h2 : |r - t| ≤ 6e-22 := h1.trans (by norm_num)
    have ha := abs_lt.mp ((abs_param phi).trans (by norm_num : (0.8661 : ℝ) < 1))
    have hst : sin t = √3 / 2 * sin phi := sin_arcsin ha.1.le ha.2.le
    have h5 : |sin r / (√3 / 2) - sin phi| ≤ 1.0e-21 := by
      have e1 : sin r / (√3 / 2) - sin phi = (sin r - sin t) / (√3 / 2) := by rw [hst]; field_simp
      rw [e1, abs_div, abs_of_pos (show 0 < √3 / 2 by positivity), div_le_iff₀ (by positivity)]
      refine ((abs_sin_sub_le r t).trans h2).trans ?_
      have : (1.73 : ℝ) ≤ √3 := le_sqrt_of_sq_le (by norm_num)
      norm_num at this ⊢; linarith
    obtain ⟨h6, h7⟩ := lat_of_sin' h h5
    refine ⟨h6.trans ?_, fun hs => (h7 hs (by norm_num)).trans (by norm_num)⟩
    have h4 : √((1.0e-21 : ℝ) / 2) ≤ 2.3e-11 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have := pi_lt_d2
    calc _ ≤ 3.15 * 2.3e-11 := mul_le_mul this.le h4 (sqrt_nonneg _) (by norm_num)
      _ ≤ 1e-10 := by norm_num

end ProjModel.Gen.projections.sphere_ops
