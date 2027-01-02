import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.lcc.s00

/-! # Lambert-93 is built, and is not the default value behind it -/


namespace ProjModel.Gen.lcc
open Real LotC

private theorem q6_rad (d : ℝ) : Rs.toRadians d = d * (π / 180) := by
  show d * (π / 180.0) = _
  norm_num

private theorem q6_trig : ∃ s1 c1 s2 c2 : ℝ, sin (49 * (π / 180)) = s1 ∧ cos (49 * (π / 180)) = c1 ∧
    sin (44 * (π / 180)) = s2 ∧ cos (44 * (π / 180)) = c2 ∧ 0 < s2 ∧ s2 < s1 ∧ 1 / 2 < c1 ∧ c1 < c2 ∧
    s1 ^ 2 + c1 ^ 2 = 1 ∧ s2 ^ 2 + c2 ^ 2 = 1 ∧ c1 * (1 + s2) * 1.02 < c2 * (1 + s1) := by
  have p := pi_pos
  have p3 := pi_gt_three
  have h1 : sin (44 * (π / 180)) < sin (49 * (π / 180)) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h2 : cos (49 * (π / 180)) < cos (44 * (π / 180)) :=
    cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h3 : 0 < sin (44 * (π / 180)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h4 : 1 / 2 < cos (49 * (π / 180)) := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have q1 := sin_sq_add_cos_sq (49 * (π / 180))
  have q2 := sin_sq_add_cos_sq (44 * (π / 180))
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, h3, h1, h4, h2, q1, q2, ?_⟩
  have d : sin (49 * (π / 180) - 44 * (π / 180)) = _ := sin_sub _ _
  have e : (0.08 : ℝ) < sin (49 * (π / 180) - 44 * (π / 180)) := by
    have x0 : 0 < 49 * (π / 180) - 44 * (π / 180) := by linarith
    have := sin_gt_sub_cube x0
    have x2 : (0.0833 : ℝ) < 49 * (π / 180) - 44 * (π / 180) := by linarith
    have x3 : 49 * (π / 180) - 44 * (π / 180) < 0.0889 := by have := pi_lt_d2; norm_num at this ⊢; linarith
    generalize 49 * (π / 180) - 44 * (π / 180) = x at *
    have x4 : x ^ 3 < 0.0889 ^ 3 := pow_lt_pow_left₀ x3 x0.le (by norm_num)
    norm_num at x4 x2 ⊢
    linarith
  rw [d] at e
  have h5 := sin_le_one (44 * (π / 180))
  have h6 : cos (49 * (π / 180)) ≤ 1 := cos_le_one _
  have h7 := mul_le_mul h6 (show 1 + sin (44 * (π / 180)) ≤ 2 by linarith) (by linarith) zero_le_one
  norm_num at e h7 ⊢
  linarith

private theorem q6_atanh {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 0.09) : 0 ≤ projmath.atanh x ∧ projmath.atanh x ≤ 0.1 := by
  have hx : Num.abs x < (fmath.SCALAR_SERIES_LIMIT : ℝ) := by
    rw [num_abs, abs_of_nonneg h0]
    show x < 0.1
    norm_num at h1 ⊢; linarith
  unfold projmath.atanh fmath.atanh_small
  rw [ite_eq_left hx]
  show 0 ≤ x * (x * x) * _ + x ∧ x * (x * x) * _ + x ≤ 0.1
  have hz0 : 0 ≤ x * x := mul_nonneg h0 h0
  have hz1 : x * x ≤ 0.01 := (mul_le_mul h1.le h1.le h0 (by norm_num)).trans (by norm_num)
  have hs : 0 ≤ fmath.estrin9 (x * x) (Rs.slice (fmath.ATANH_TAIL : Array ℝ) 0 9) ∧
      fmath.estrin9 (x * x) (Rs.slice (fmath.ATANH_TAIL : Array ℝ) 0 9) ≤ 1 := by
    generalize x * x = z at hz0 hz1
    show 0 ≤ ((1.0 : ℝ) / 3.0 + 1.0 / 5.0 * z + z * z * (1.0 / 7.0 + 1.0 / 9.0 * z)) +
        z * z * (z * z) * ((1.0 / 11.0 + 1.0 / 13.0 * z) + z * z * (1.0 / 15.0 + 1.0 / 17.0 * z)) +
        z * z * (z * z) * (z * z * (z * z)) * (1.0 / 19.0) ∧ ((1.0 : ℝ) / 3.0 + 1.0 / 5.0 * z + z * z * (1.0 / 7.0 + 1.0 / 9.0 * z)) +
        z * z * (z * z) * ((1.0 / 11.0 + 1.0 / 13.0 * z) + z * z * (1.0 / 15.0 + 1.0 / 17.0 * z)) +
        z * z * (z * z) * (z * z * (z * z)) * (1.0 / 19.0) ≤ 1
    have a1 : z * z ≤ 0.01 := (mul_le_mul hz1 hz1 hz0 (by norm_num)).trans (by norm_num)
    have a0 : 0 ≤ z * z := mul_nonneg hz0 hz0
    have b1 : z * z * (z * z) ≤ 0.01 := (mul_le_mul a1 a1 a0 (by norm_num)).trans (by norm_num)
    have b0 : 0 ≤ z * z * (z * z) := mul_nonneg a0 a0
    have c1 : z * z * (z * z) * (z * z * (z * z)) ≤ 0.01 := (mul_le_mul b1 b1 b0 (by norm_num)).trans (by norm_num)
    refine ⟨by positivity, ?_⟩
    have d1 : z * z * (1.0 / 7.0 + 1.0 / 9.0 * z) ≤ 0.01 * 1 :=
      mul_le_mul a1 (by norm_num at hz1 ⊢; linarith) (by positivity) (by norm_num)
    have d2 : z * z * (1.0 / 15.0 + 1.0 / 17.0 * z) ≤ 0.01 * 1 :=
      mul_le_mul a1 (by norm_num at hz1 ⊢; linarith) (by positivity) (by norm_num)
    have d3 : z * z * (z * z) * ((1.0 / 11.0 + 1.0 / 13.0 * z) + z * z * (1.0 / 15.0 + 1.0 / 17.0 * z)) ≤ 0.01 * 1 :=
      mul_le_mul b1 (by norm_num at hz1 d2 ⊢; linarith) (by positivity) (by norm_num)
    norm_num at hz1 d1 d3 c1 ⊢
    linarith
  have hc0 : 0 ≤ x * (x * x) := mul_nonneg h0 hz0
  have hc1 : x * (x * x) ≤ 0.001 := (mul_le_mul h1.le hz1 hz0 (by norm_num)).trans (by norm_num)
  obtain ⟨s0, s1⟩ := hs
  refine ⟨add_nonneg (mul_nonneg hc0 s0) h0, ?_⟩
  have := mul_le_mul hc1 s1 s0 (by norm_num)
  norm_num at this h1 ⊢
  linarith

/-- With the ellipsoid GRS 80 the cone of Lambert-93 is accepted, so the constant of the library is that cone and not the
empty one it would fall back on, and its exponent is above zero: the cone opens to the south. -/
theorem q6_lambert93 : Lcc.try_new (α := ℝ) ellipsoid.Ellipsoid.grs80 Cone.lambert93 = .ok Lcc.lambert93 ∧
    0 < (Lcc.lambert93 : Lcc ℝ).n := by
  suffices h : ∃ L, Lcc.try_new (α := ℝ) ellipsoid.Ellipsoid.grs80 Cone.lambert93 = .ok L ∧ 0 < L.n by
    obtain ⟨L, h, hn⟩ := h
    have e : (Lcc.lambert93 : Lcc ℝ) = L := by unfold Lcc.lambert93; rw [h]; rfl
    rw [e]; exact ⟨h, hn⟩
  obtain ⟨ell, hell, hes, he⟩ : ∃ ell, (ellipsoid.Ellipsoid.grs80 : ellipsoid.Ellipsoid ℝ) = ell ∧
      ell.es = 1 / 298.257222101 * (2 - 1 / 298.257222101) ∧ ell.e = √ell.es := by
    refine ⟨_, rfl, ?_⟩
    have h1 : ¬ ((6378137.0 : ℝ) ≤ 0.0) := by norm_num
    have h2 : ¬ ((298.257222101 : ℝ) ≤ 1.0) := by norm_num
    unfold ellipsoid.Ellipsoid.grs80 ellipsoid.Ellipsoid.try_new
    simp only [num_isFinite, not_true, or_self, ite_false, h1, h2]
    show (1.0 : ℝ) / 298.257222101 * (2.0 - 1.0 / 298.257222101) = _ ∧ _
    exact ⟨by norm_num, rfl⟩
  rw [hell]
  have es0 : 0 < ell.es := by rw [hes]; norm_num
  have es1 : ell.es < 0.0067 := by rw [hes]; norm_num
  have e0 : 0 ≤ ell.e := by rw [he]; exact sqrt_nonneg _
  have e1 : ell.e < 0.082 := by rw [he, sqrt_lt' (by norm_num)]; norm_num at es1 ⊢; linarith
  obtain ⟨s1, c1, s2, c2, hs1, hc1, hs2, hc2, p2, p12, pc1, pc12, q1, q2, q3⟩ := q6_trig
  have p1 : 0 < s1 := p2.trans p12
  have pc2 : 0 < c2 := by linarith
  have c1' : 0 < c1 := by linarith
  have b1 : s1 ≤ 1 := hs1 ▸ sin_le_one _
  have b2 : s2 ≤ 1 := by linarith
  have w : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 < 1 - ell.es * s * s := by
    intro s h0 h1
    have : ell.es * s * s ≤ 0.0067 * 1 * 1 :=
      mul_le_mul (mul_le_mul es1.le h1 h0.le (by norm_num)) h1 h0.le (by norm_num)
    norm_num at this; linarith
  have w1 := w s1 p1 b1
  have w2 := w s2 p2 b2
  have m1 : 0 < msfn s1 c1 ell.es := div_pos c1' (sqrt_pos.2 (by rw [LotC.one_lit]; exact w1))
  have m2 : 0 < msfn s2 c2 ell.es := div_pos pc2 (sqrt_pos.2 (by rw [LotC.one_lit]; exact w2))
  have m12 : msfn s1 c1 ell.es < msfn s2 c2 ell.es := by
    show c1 / √((1.0 : ℝ) - ell.es * s1 * s1) < c2 / √((1.0 : ℝ) - ell.es * s2 * s2)
    rw [LotC.one_lit]
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, div_pow, div_pow, sq_sqrt w1.le, sq_sqrt w2.le,
      div_lt_div_iff₀ w1 w2]
    have k : c1 ^ 2 * (1 - ell.es * s2 * s2) - c2 ^ 2 * (1 - ell.es * s1 * s1) = -((s1 ^ 2 - s2 ^ 2) * (1 - ell.es)) := by
      linear_combination (1 - ell.es * s2 ^ 2) * q1 - (1 - ell.es * s1 ^ 2) * q2
    have : 0 < (s1 ^ 2 - s2 ^ 2) * (1 - ell.es) := mul_pos (sub_pos.2 (pow_lt_pow_left₀ p12 p2.le two_ne_zero)) (by norm_num at es1; linarith)
    linarith
  have at' : ∀ s : ℝ, 0 < s → s ≤ 1 → 1 ≤ rexp (ell.e * projmath.atanh (ell.e * s)) ∧
      rexp (ell.e * projmath.atanh (ell.e * s)) ≤ 1.02 := by
    intro s h0 h1
    have h2 : ell.e * s < 0.09 := by
      have := mul_le_mul e1.le h1 h0.le (by norm_num)
      norm_num at this ⊢; linarith
    obtain ⟨a0, a1⟩ := q6_atanh (mul_nonneg e0 h0.le) h2
    have a2 := mul_nonneg e0 a0
    have a3 := mul_le_mul e1.le a1 a0 (by norm_num)
    refine ⟨one_le_exp a2, ?_⟩
    have a4 := one_sub_le_exp_neg (ell.e * projmath.atanh (ell.e * s))
    rw [exp_neg] at a4
    generalize ell.e * projmath.atanh (ell.e * s) = v at *
    have a5 : 0 < rexp v := exp_pos v
    have a6 := mul_le_mul_of_nonneg_right a4 a5.le
    rw [inv_mul_cancel₀ a5.ne'] at a6
    have a7 := mul_le_mul_of_nonneg_right a3 a5.le
    norm_num at a7 ⊢
    linarith
  have tsf : ∀ d s c : ℝ, 0 < s → cos d = c → tsfn d s ell.e = rexp (ell.e * projmath.atanh (ell.e * s)) * (c / (1 + s)) := by
    intro d s c h0 h1
    unfold tsfn
    dsimp only
    rw [ite_eq_left (show s > 0.0 by rw [LotC.zero_lit]; exact h0), LotC.one_lit, num_cos, h1]
    rfl
  have t1 := tsf _ s1 c1 p1 hc1
  have t2 := tsf _ s2 c2 p2 hc2
  obtain ⟨x1, x2⟩ := at' s1 p1 b1
  obtain ⟨y1, y2⟩ := at' s2 p2 b2
  have T1 : 0 < tsfn (49 * (π / 180)) s1 ell.e := by rw [t1]; positivity
  have T2 : 0 < tsfn (44 * (π / 180)) s2 ell.e := by rw [t2]; positivity
  have T12 : tsfn (49 * (π / 180)) s1 ell.e < tsfn (44 * (π / 180)) s2 ell.e := by
    rw [t1, t2]
    have k1 : 1.02 * (c1 / (1 + s1)) < c2 / (1 + s2) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    have k2 := mul_le_mul_of_nonneg_right x2 (show 0 ≤ c1 / (1 + s1) by positivity)
    have k3 := mul_le_mul_of_nonneg_right y1 (show 0 ≤ c2 / (1 + s2) by positivity)
    linarith
  have L1 : Real.log (msfn s1 c1 ell.es / msfn s2 c2 ell.es) < 0 :=
    log_neg (div_pos m1 m2) ((div_lt_one m2).2 m12)
  have L2 : Real.log (tsfn (49 * (π / 180)) s1 ell.e / tsfn (44 * (π / 180)) s2 ell.e) < 0 :=
    log_neg (div_pos T1 T2) ((div_lt_one T2).2 T12)
  have N := div_pos_of_neg_of_neg L1 L2
  have cone : (Cone.lambert93 : Cone ℝ) = ⟨3, 46.5, 49, 44, 700000, 6600000, 1⟩ := by
    unfold Cone.lambert93
    congr 1 <;> norm_num
  have p3 := pi_gt_three
  have p0 := pi_pos
  have eps : (EPS10 : ℝ) < 0.01 := by unfold EPS10; norm_num
  have g1 : ¬ ((1 : ℝ) = 0) := one_ne_zero
  have g2 : ¬ ((0.999 : ℝ) < ell.es) := by norm_num at es1 ⊢; linarith
  have g3 : ¬ (|49 * (π / 180) + 44 * (π / 180)| < EPS10) := by
    rw [abs_of_nonneg (by positivity)]; norm_num at eps; linarith
  have g4 : ¬ (|c1| < EPS10 ∨ π / 2 ≤ |49 * (π / 180)|) := by
    rw [abs_of_pos c1', abs_of_nonneg (by positivity)]; norm_num at eps
    rintro (h | h) <;> linarith
  have g5 : ¬ (|c2| < EPS10 ∨ π / 2 ≤ |44 * (π / 180)|) := by
    rw [abs_of_pos pc2, abs_of_nonneg (by positivity)]; norm_num at eps
    rintro (h | h) <;> linarith
  have g6 : EPS10 ≤ |49 * (π / 180) - 44 * (π / 180)| := by
    rw [abs_of_nonneg (by linarith)]; norm_num at eps; linarith
  have g7 : ¬ (|(|46.5 * (π / 180)| - π / 2)| < EPS10) := by
    rw [abs_of_nonneg (show 0 ≤ 46.5 * (π / 180) by positivity), abs_of_nonpos (by norm_num; linarith)]
    norm_num at eps ⊢; linarith
  rw [cone]
  unfold Lcc.try_new Lcc.from_radians
  simp only [q6_rad, num_isFinite, num_eq, num_lt, num_le, num_abs, num_sin, num_cos, num_ln, fracPi2_real, gt_iff_lt, ge_iff_le,
    hs1, hc1, hs2, hc2, ellipsoid.Ellipsoid.es', ellipsoid.Ellipsoid.e', g1, g2, g3, g4, g5, g6, g7, not_true, false_or, or_false,
    ite_false, decide_true, ite_true, LotC.zero_lit, L1.ne, L2.ne, N.ne', Array.all_eq_true, implies_true]
  exact ⟨_, rfl, N⟩

end ProjModel.Gen.lcc
