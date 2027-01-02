import ProjProofs.Projections.Z6GeodInverseT

/-! # `geodesic`: two places on the equator, there and back, whatever their longitudes -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

set_option maxHeartbeats 1000000 in
/-- The start of the solver for two places on the equator, nearly opposite, on an oblate ellipsoid. -/
theorem z6_equator_start (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (gn : g.n = f / (2 - f)) (f0 : 0 < f) (hf : |f| ≤ 1 / 100) (d1 d2 lam ξ : ℝ)
    (c : Array ℝ) (ξ0 : 0 < ξ) (ξ1 : ξ < 1) (hl : π - lam = f * π * ξ) :
    let st := g.inverse_start 0 1 d1 0 1 d2 lam (sin lam) (cos lam) c
    st.1.sig12 = -1 ∧ st.1.salp1 = ξ ∧ st.1.calp1 = -√(1 - ξ ^ 2) ∧ st.2 = c := by
  have pp := pi_pos
  have f1 : f ≤ 1 / 100 := (le_abs_self _).trans hf
  have fp : 0 < f * π := by positivity
  have g1 : 0 < π - lam := by rw [hl]; positivity
  have g2 : π - lam < f * π := by rw [hl]; exact mul_lt_of_lt_one_right fp ξ1
  have fp1 : f * π ≤ 0.0315 := by
    have := mul_le_mul f1 pi_lt_d2.le pp.le (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have p3 := pi_gt_three
  have sl0 : 0 < sin lam := by rw [← sin_pi_sub]; exact sin_pos_of_pos_of_lt_pi g1 (by norm_num at fp1; linarith)
  have sl1 : sin lam < f * π := by rw [← sin_pi_sub]; exact (sin_lt g1).trans g2
  have cl : cos lam < 0 := by
    refine cos_neg_of_pi_div_two_lt_of_lt ?_ (by linarith)
    norm_num at fp1; linarith
  have sq' (x : ℝ) : Gen.geodesic.sq x = x * x := by simp [Gen.geodesic.sq]
  have l1 : (0.1 : ℝ) = 1 / 10 := by norm_num
  have l2 : (-1.0 : ℝ) = -1 := by norm_num
  have l3 : (0.5 : ℝ) = 1 / 2 := by norm_num
  have l4 : (2.0 : ℝ) = 2 := by norm_num
  have l5 : (6.0 : ℝ) = 6 := by norm_num
  have n0 : 0 < f / (2 - f) := div_pos f0 (by linarith)
  have n1 : ¬ 1 / 10 < |f / (2 - f)| := by rw [abs_of_pos n0, not_lt, div_le_iff₀ (by linarith)]; linarith
  have short : ¬ (lam < 1 / 2) := by norm_num at fp1 ⊢; linarith
  have c1 : ¬ 0 ≤ cos lam := not_le.mpr cl
  have hyp : √(sin lam ^ 2 + 0 ^ 2) = sin lam := by rw [show sin lam ^ 2 + (0 : ℝ) ^ 2 = sin lam ^ 2 by ring, sqrt_sq sl0.le]
  have c2 : ¬ 6 * |f / (2 - f)| * π * (1 * 1) ≤ sin lam := by
    rw [not_le, abs_of_pos n0]
    refine sl1.trans_le ?_
    have : f ≤ 6 * (f / (2 - f)) := by rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith
    have := mul_le_mul_of_nonneg_right this pp.le
    linarith
  have at1 : Complex.arg ⟨-cos lam, -sin lam⟩ = lam - π := by
    have : (⟨-cos lam, -sin lam⟩ : ℂ) = ((1 : ℝ) : ℂ) * (Complex.cos ((lam - π : ℝ)) + Complex.sin ((lam - π : ℝ)) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_sub_pi, sin_sub_pi]
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
    rw [this]
    exact Complex.arg_mul_cos_add_sin_mul_I one_pos ⟨by norm_num at fp1; linarith, by linarith⟩
  have th : (0 : ℝ) / (2 * (1 + √(1 + 0)) + 0) = 0 := by simp
  have A3' : A3 0 (f / (2 - f)) = 1 := by simp [A3, a3, ev]
  have hx : (lam - π) / (f * 1 * 1 * π) = -ξ := by rw [show lam - π = -(f * π * ξ) by linarith]; field_simp
  have tl : -(tol1 (α := ℝ)) < 0 := by
    have : (0 : ℝ) < tol1 := by unfold tol1; simp only [num_mul]; have : (0 : ℝ) < TOL0 := by show (0 : ℝ) < 2 ^ (-52 : ℤ); positivity
                                norm_num; exact this
    linarith
  have xt : (-1 : ℝ) - xthresh < -ξ := by
    have : (0 : ℝ) ≤ xthresh := by unfold xthresh tol2; simp only [num_mul, num_sqrt]; positivity
    linarith
  have mn : min 1 ξ = ξ := min_eq_right ξ1.le
  have unit : norm2 ξ (-√(1 - ξ * ξ)) = (ξ, -√(1 - ξ ^ 2)) := by
    have : √(1 - ξ * ξ) ^ 2 = 1 - ξ * ξ := sq_sqrt (by nlinarith only [ξ0, ξ1])
    simp only [norm2, id_run, id_pure, num_hypot, num_div]
    rw [show ξ ^ 2 + (-√(1 - ξ * ξ)) ^ 2 = 1 by rw [neg_sq, this]; ring, sqrt_one, div_one, div_one, show ξ * ξ = ξ ^ 2 by ring]
  intro st
  have hst : st = g.inverse_start 0 1 d1 0 1 d2 lam (sin lam) (cos lam) c := rfl
  clear_value st
  have bsh : ∀ (p q u : Prop) [Decidable p] [Decidable q] [Decidable u],
      ((decide p && decide q && decide u) = true) = ((p ∧ q) ∧ u) := by simp
  unfold Geodesic.inverse_start at hst
  simp only [id_run, id_pure, id_bind, num_le, num_ge, num_lt, num_gt, gt_iff_lt, ge_iff_le, zero_lit, one_lit, l1, l2, l3, l4, l5, sq', num_mul,
      num_sub, num_add, num_div,
    num_sqrt, num_abs, num_neg, num_pi, num_min, num_hypot, bsh, num_atan2, mul_zero, zero_mul, short, and_false, false_and, ↓reduceIte, c1,
        zero_div, sub_zero, add_zero, hyp, gn, n1, mul_one,
    one_mul, zero_add, or_false, false_or, hg.flat, f0.le] at hst
  simp only [mul_one] at c2
  simp only [c2, ↓reduceIte, at1, x3_r_a3f hg, th, A3', mul_one, mul_one] at hst hx
  simp only [hx, tl, xt, and_self, ↓reduceIte, neg_neg, mn, not_le.mpr ξ0, not_false_eq_true, unit] at hst
  rw [hst]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `direct` along the equator. -/
theorem z6_direct_east (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lon1 s az w : ℝ) (ww : w ^ 2 = 1)
    (y2 : sin (az * (π / 180)) = w) (y1 : cos (az * (π / 180)) = 0) :
    (g.direct 0 lon1 az s).1 = 0 ∧ ∃ k : ℤ, (g.direct 0 lon1 az s).2 * (π / 180) = lon1 * (π / 180) + w * (s / a) + 2 * π * k := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have t1 : (tiny : ℝ) ≤ 1 := by have := z6_tiny.2; norm_num at this ⊢; linarith
  have cr : cosReduced (1 - f) 0 = 1 := by simp [cosReduced]
  have sr : sinReduced (1 - f) 0 = 0 := by simp [sinReduced]
  have w0 : w ≠ 0 := by intro z; rw [z] at ww; norm_num at ww
  have b0 : a * (1 - f) ≠ 0 := (mul_pos ha g0).ne'
  obtain ⟨r1, k, r2⟩ := z6_direct_exact g a f hg ha hf 0 lon1 az (s / (a * (1 - f))) w 0 0 (by norm_num) (by rw [cr]; exact t1) le_rfl
      (fun _ => rfl) w0
    (by rw [ww]; ring) (by rw [y2, cr, mul_one]) (by rw [sr, zero_mul]) (by rw [y1]; ring)
  rw [mul_div_cancel₀ _ b0] at r1 r2
  have th : third ((0 : ℝ) ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) = 0 := by simp [third]
  have sc (t : ℝ) : series (C1 0) t = 0 ∧ series (C1p 0) t = 0 ∧ series5 (C3 0 (f / (2 - f))) t = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [series, series5, C1, C1p, C3, c1, c1p, c3, ev, Finset.sum_range_succ]
  have A1' : A1 0 = 1 := by simp [A1]
  have A3' : A3 0 (f / (2 - f)) = 1 := by simp [A3, a3, ev]
  simp only [th, (sc _).1, (sc _).2.1, A1', zero_add, add_zero, div_one] at r1 r2
  refine ⟨?_, k, ?_⟩
  · rw [r1, zero_mul, x3_d_atan2dx_eq _ _ (Or.inl ?_)]
    · have : 0 < (1 - f) * cosB w 0 (s / (a * (1 - f))) := mul_pos g0 (by unfold cosB; rw [zero_mul, ww]; norm_num)
      rw [show (⟨(1 - f) * cosB w 0 (s / (a * (1 - f))), 0⟩ : ℂ) = (((1 - f) * cosB w 0 (s / (a * (1 - f))) : ℝ) : ℂ) from rfl,
          Complex.arg_ofReal_of_nonneg this.le,
        zero_div]
    · exact (mul_pos g0 (by unfold cosB; rw [zero_mul, ww]; norm_num)).ne'
  · have ls : lonSphere w 0 0 (s / (a * (1 - f))) = w * (s / (a * (1 - f))) := by
      unfold lonSphere cosB
      simp only [zero_mul, ww]
      simp
      ring
    have L : lonT f 0 (f / (2 - f)) w 0 0 (s / (a * (1 - f))) = w * (s / a) := by
      unfold lonT seriesLon
      rw [ls, (sc _).2.2, (sc _).2.2, A3']
      field_simp
      ring
    rw [r2, L]

set_option maxHeartbeats 1000000 in
/-- **There and back on the equator of an oblate ellipsoid, beyond `180 (1 - f)` degrees**, where the shortest line leaves the equator. The place
comes back within `245 |n|^7` rad in latitude and, by whole turns, `8 * 2^-52 + 250 |n|^7` rad in longitude. -/
theorem z6_equator_beyond (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (gn : g.n = f / (2 - f)) (ha : 0 < a) (f0 : 0 < f) (hf : |f| ≤ 1 / 100)
    (lon1 lon2 d : ℝ) (hd : (ang_diff lon1 lon2).1 = d) (d1 : |d| < 180) (df : 180 - |d| < f * 180)
    (s az la lo : ℝ) (there : g.inverse 0 lon1 0 lon2 = (s, az)) (again : g.direct 0 lon1 az s = (la, lo)) :
    0 ≤ s ∧ |la * (π / 180)| ≤ 245 * |f / (2 - f)| ^ 7 ∧
      ∃ k : ℤ, |(lo - lon2 - 360 * k) * (π / 180)| ≤ 8 * 2 ^ (-52 : ℤ) + 250 * |f / (2 - f)| ^ 7 + 1e-90 := by
  have pp := pi_pos
  have f1 : f ≤ 1 / 100 := (le_abs_self _).trans hf
  have g0 : 0 < 1 - f := by linarith
  have dg : (0 : ℝ) < π / 180 := by positivity
  obtain ⟨t0, t1⟩ := z6_tiny
  have tt : (tiny : ℝ) ≤ 1 := by norm_num at t1 ⊢; linarith
  have cr : cosReduced (1 - f) 0 = 1 := by simp [cosReduced]
  have z0 : |(0 : ℝ)| ≤ 90 := by norm_num
  have cc : (tiny : ℝ) ≤ cosReduced (1 - f) 0 := by rw [cr]; exact tt
  have dp : 0 < |d| := by linarith
  have d0 : d ≠ 0 := abs_pos.mp dp
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = |d| * (π / 180) := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = (180 - |d|) / (f * 180) := ⟨_, rfl⟩
  have ξ0 : 0 < ξ := by rw [hξ]; exact div_pos (by linarith) (by positivity)
  have ξ1 : ξ < 1 := by rw [hξ, div_lt_one (by positivity)]; exact df
  have hl : π - lam = f * π * ξ := by rw [hlam, hξ]; field_simp
  have l0 : 0 < lam := by rw [hlam]; positivity
  have l1 : lam < π := by have : 0 < f * π * ξ := by positivity
                          linarith
  have S1 : farS g 0 0 = 0 := by simp [farS, far, near, sinReduced]
  have C1 : farC g 0 0 = 1 := by simp [farC, far, near, cosReduced]
  have S2 : nearS g 0 0 = 0 := by simp [nearS, far, near, sinReduced]
  have C2 : nearC g 0 0 = 1 := by simp [nearC, far, near, cosReduced]
  obtain ⟨b1, b2, b3, b4⟩ := z6_equator_start g a f hg gn f0 hf √(1 + g.ep2 * (0 * 0)) √(1 + g.ep2 * (0 * 0)) lam ξ #[0, 0, 0, 0, 0, 0, 0] ξ0 ξ1 hl
  have hb : begun g 0 0 d = g.inverse_start 0 1 √(1 + g.ep2 * (0 * 0)) 0 1 √(1 + g.ep2 * (0 * 0)) lam (sin lam) (cos lam) #[0, 0, 0, 0, 0, 0, 0] := by
    unfold begun; rw [S1, C1, S2, C2, ← hlam]
  have hr : solved g 0 0 d = rounds g 0 1 √(1 + g.ep2 * (0 * 0)) 0 1 √(1 + g.ep2 * (0 * 0)) (sin lam) (cos lam) ξ
      (-√(1 - ξ ^ 2)) #[0, 0, 0, 0, 0, 0, 0] := by
    unfold solved; rw [S1, C1, S2, C2, ← hlam, hb, b2, b3, b4]
  have long : ¬ ShortLine g 0 0 d := by unfold ShortLine; rw [hb, b1]; norm_num
  have small := z6_equator_rounds g a f hg f0 hf √(1 + g.ep2 * (0 * 0)) √(1 + g.ep2 * (0 * 0)) lam ξ
    #[0, 0, 0, 0, 0, 0, 0] rfl ξ0 ξ1 hl l0
  rw [← hr] at small
  have N0 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  by_cases due : (solved g 0 0 d).calp1 = 0
  swap
  · have hne : (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 → ¬ (f ≤ 0 ∨ f * 180 ≤ 180 - |d|) ∧ (solved g 0 0 d).calp1 ≠ 0 :=
      fun _ => ⟨not_or.mpr ⟨not_le.mpr f0, not_le.mpr df⟩, due⟩
    obtain ⟨-, k1, -, k2⟩ := z6_solution_link g a f hg ha hf 0 lon1 0 lon2 d z0 z0 cc cc hne hd d0 d1 long
    obtain ⟨m1, m2, -⟩ := z6_geodesic_there_and_back g a f hg ha hf 0 lon1 0 lon2 d z0 z0 cc cc hne hd d0 d1 long s az la lo there again
    have e : g.inverse 0 lon1 0 lon2 = ((g.inverse_solution 0 lon1 0 lon2 (GEOD_DISTANCE (α := ℝ))).s12, _) := rfl
    rw [there, Prod.mk.injEq] at e
    have N1 : |f / (2 - f)| ^ 7 ≤ (1 / 100) ^ 7 := by
      gcongr
      rw [abs_div, abs_of_pos (show 0 < 2 - f by linarith), div_le_iff₀ (by linarith)]; linarith
    obtain ⟨k, m3⟩ := m2 (by rw [zero_mul, cos_zero]; norm_num at N1 ⊢; linarith)
    refine ⟨by rw [e.1]; exact k1, by rwa [sub_zero] at m1, k, m3.trans ?_⟩
    rw [k2, zero_mul, cos_zero, div_one]
    have := small.le
    norm_num at this ⊢; linarith
  have east := z6_rounds_end g 0 1 √(1 + g.ep2 * (0 * 0)) 0 1 √(1 + g.ep2 * (0 * 0)) (sin lam) (cos lam) ξ (-√(1 - ξ ^ 2))
      (c := #[0, 0, 0, 0, 0, 0, 0]) rfl
    ξ0 (by rw [neg_sq, sq_sqrt (by nlinarith only [ξ0, ξ1])]; ring) (fun sa ca sl c s0 o hc => z6_lambda_size g a f hg _ _ _ _ _ _ _ _ _ _ sl hc)
  simp only [← hr] at east
  obtain ⟨r1, r2, r3, ⟨sl, c', r4, r5⟩, -⟩ := east
  have sa1 : (solved g 0 0 d).salp1 = 1 := by rw [due] at r2; nlinarith only [r2, r1]
  rw [due, sa1] at r5
  obtain ⟨v1, v2, v3, v4, v5⟩ := z6_equator_east g a f hg hf √(1 + g.ep2 * (0 * 0)) √(1 + g.ep2 * (0 * 0)) lam sl c' r4 l0 l1
  rw [← r5] at v1 v2 v3 v4 v5
  obtain ⟨S1', C1', S2', C2', sF, p1, p2, u1, u2, le, hp, n1, n2, m1, m2, a1, a2, -⟩ := z6_frame g a f hg hf 0 0 z0 z0 cc cc
  have off : ¬ (farS g 0 0 = 0 ∧ (g.f ≤ 0 ∨ g.f * 180 ≤ 180 - |d|)) := by
    rw [hg.flat]; rintro ⟨-, y⟩; exact not_or.mpr ⟨not_le.mpr f0, not_le.mpr df⟩ y
  obtain ⟨q1, -, q3⟩ := z6_solution_rounds g 0 lon1 0 lon2 d (farS g 0 0) (farC g 0 0) (nearS g 0 0) (nearC g 0 0) _ _ _ _
    z0 z0 hd (by rw [← hlam]; exact (sin_pos_of_pos_of_lt_pi l0 l1).ne') hp (x3_d_sincosdx_eq _) (x3_d_sincosdx_eq _) n1 n2 m1 m2 off a1 a2 long
  obtain ⟨z1, z2, -, -⟩ := q3 (lt_irrefl _)
  obtain ⟨sol, hsol⟩ : ∃ sol, sol = g.inverse_solution 0 lon1 0 lon2 (GEOD_DISTANCE (α := ℝ)) := ⟨_, rfl⟩
  rw [← hsol] at q1 z1 z2
  have q1 : sol.s12 = (g.lengths (solved g 0 0 d).lam.eps (solved g 0 0 d).lam.sig12 (solved g 0 0 d).lam.p1 (solved g 0 0 d).lam.p2
    (farC g 0 0, nearC g 0 0) 3 (solved g 0 0 d).ca).1.s12b * g.b := q1
  have z1 : sol.salp1 = (solved g 0 0 d).salp1 * (if d < 0 then -1 else 1) := z1
  have z2 : sol.calp1 = (solved g 0 0 d).calp1 * south 0 0 := z2
  rw [sa1, one_mul] at z1
  rw [due, zero_mul] at z2
  have E : |eastE f| ≤ 1e-100 := by
    have h1 : |tiny ^ 2 * (f * (2 - f) / (1 - f) ^ 2)| ≤ 1e-101 := by
      have q : (99 / 100) ^ 2 ≤ (1 - f) ^ 2 := by gcongr; linarith
      have q2 : f * (2 - f) / (1 - f) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have q3 : 0 ≤ f * (2 - f) / (1 - f) ^ 2 := div_nonneg (mul_nonneg f0.le (by linarith)) (by positivity)
      have q4 : (tiny : ℝ) ^ 2 ≤ 1e-101 := by
        have : (tiny : ℝ) ^ 2 ≤ (1e-51) ^ 2 := by gcongr; norm_num at t1 ⊢; linarith
        norm_num at this ⊢; linarith
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) q2).trans q4
    have := z6_third_slow (h1.trans (by norm_num)) (show |(0 : ℝ)| ≤ 3 / 100 by norm_num)
    rw [show third 0 = 0 by simp [third], sub_zero, sub_zero] at this
    exact this.trans (h1.trans (by norm_num))
  obtain ⟨e0, e1⟩ := abs_le.mp E
  have e2 : (0 : ℝ) < 1 - eastE f := by norm_num at e1; linarith
  rw [v2, v3, v4, v5, z6_lengths_distance g e2.ne' (-π) 0 _ _ _ r3, hg.polar] at q1
  have sc (t : ℝ) (h : sin t = 0) : series (X3Geodesic.C1 (eastE f)) t = 0 := by
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h
    unfold series
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← hk, show ((l + 1 : ℕ) : ℝ) * (2 * ((k : ℝ) * π)) = (((l + 1 : ℕ) * (2 * k) : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi, mul_zero]
  have len : seriesLength (eastE f) 0 - seriesLength (eastE f) (-π) = A1 (eastE f) * π := by
    unfold seriesLength; rw [sc 0 sin_zero, sc (-π) (by simp)]; ring
  rw [len] at q1
  have A : |A1 (eastE f) - 1| ≤ 1e-98 := by
    obtain ⟨e, he⟩ : ∃ e, e = eastE f := ⟨_, rfl⟩
    rw [← he] at E e0 e1 e2 ⊢
    have h : A1 e - 1 = (e + e ^ 2 / 4 + e ^ 4 / 64 + e ^ 6 / 256) / (1 - e) := by unfold A1; field_simp; ring
    have w1 : |e| ≤ 1 := E.trans (by norm_num)
    have w (n : ℕ) (hn : n ≠ 0) : |e ^ n| ≤ 1e-100 := by rw [abs_pow]; exact (pow_le_of_le_one (abs_nonneg _) w1 hn).trans E
    have w2 := abs_le.mp (w 2 two_ne_zero)
    have w4 := abs_le.mp (w 4 (by norm_num))
    have w6 := abs_le.mp (w 6 (by norm_num))
    rw [h, abs_div, abs_of_pos e2, div_le_iff₀ e2, abs_le]
    norm_num at e0 e1 w2 w4 w6 ⊢
    constructor <;> linarith [w2.1, w2.2, w4.1, w4.2, w6.1, w6.2]
  obtain ⟨A0, A2⟩ := abs_le.mp A
  have W2 : (if d < 0 then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
  have W1 : |if d < 0 then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
  have dd : |d| * (if d < 0 then (-1 : ℝ) else 1) = d := by
    split_ifs with w
    · rw [abs_of_neg w]; ring
    · rw [abs_of_nonneg (not_lt.mp w)]; ring
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = if d < 0 then -1 else 1 := ⟨_, rfl⟩
  rw [← hw] at z1 W2 W1 dd
  have e : g.inverse 0 lon1 0 lon2 = (sol.s12, atan2dx sol.salp1 sol.calp1) := by rw [hsol]; rfl
  rw [there, Prod.mk.injEq, z1, z2] at e
  obtain ⟨y2, y1⟩ := z6_azimuth (x := w) (y := 0) (by rw [W2]; ring)
  rw [← e.2] at y1 y2
  obtain ⟨x1, k, x2⟩ := z6_direct_east g a f hg ha hf lon1 s az w W2 y2 y1
  rw [again] at x1 x2
  simp only at x1 x2
  have sA : s / a = A1 (eastE f) * π * (1 - f) := by rw [e.1, q1]; field_simp
  have Ap : 0 < A1 (eastE f) := by norm_num at A0; linarith
  refine ⟨by rw [e.1, q1]; positivity, by rw [x1, zero_mul, abs_zero]; positivity, ?_⟩
  obtain ⟨-, ⟨j, hj⟩, -⟩ := ang_diff_spec lon1 lon2
  rw [hd] at hj
  refine ⟨k - j, ?_⟩
  have err : (lo - lon2 - 360 * ((k - j : ℤ) : ℝ)) * (π / 180) = w * (s / a - lam) := by
    push_cast
    rw [hlam]
    linear_combination x2 + (π / 180) * hj + (π / 180) * dd
  rw [err, abs_mul, W1, one_mul, sA]
  have third1 := (z6_equA hf (y := tiny) (y' := 0) (by rw [abs_of_pos t0]; exact tt) (by norm_num)).2
  have q4 : (tiny : ℝ) ^ 2 ≤ 1e-101 := by
    have : (tiny : ℝ) ^ 2 ≤ (1e-51) ^ 2 := by gcongr; norm_num at t1 ⊢; linarith
    norm_num at this ⊢; linarith
  have v1 : (solved g 0 0 d).lam.lam12 = π - lam - f * equA f tiny * π := v1
  rw [show A1 (eastE f) * π * (1 - f) - lam = (solved g 0 0 d).lam.lam12 + ((A1 (eastE f) - 1) * (π * (1 - f)) + (equA f tiny - 1) * (f * π)) by
      rw [v1]; ring]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(A1 (eastE f) - 1) * (π * (1 - f)) + (equA f tiny - 1) * (f * π)| ≤ 1e-90 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (A1 (eastE f) - 1), abs_mul (equA f tiny - 1), abs_of_pos (show 0 < π * (1 - f) by positivity), abs_of_pos
        (show 0 < f * π by positivity)]
    have pl := pi_lt_d2
    have g1 : π * (1 - f) ≤ 4 := by nlinarith only [pl, f0, pp]
    have g2 : f * π ≤ 4 := by nlinarith only [pl, f1, pp]
    have h1 := mul_le_mul A g1 (by positivity) (by norm_num)
    have h2 := mul_le_mul (third1.trans (mul_le_mul_of_nonneg_left q4 (by norm_num))) g2 (by positivity) (by norm_num)
    norm_num at h1 h2 ⊢; linarith
  have := small.le
  norm_num at this h1 ⊢; linarith

end ProjModel.Z6Geod
