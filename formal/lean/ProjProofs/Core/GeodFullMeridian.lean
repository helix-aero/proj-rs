import ProjProofs.Core.GeodSeries
import ProjProofs.Core.GeodSphere
import ProjModel.Gen.geod

/-! # `geod`: the inverse problem between two points of one meridian of a sphere -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic.FullF1

open LotC ProjModel.Gen.geodesic

private theorem meridian_outmask_eq : Rs.bitAnd (GEOD_DISTANCE (α := ℝ)) (OUT_ALL (α := ℝ)) = 1024 := by
  show Rs.bitAnd (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) 32640 = 1024
  decide

private theorem meridian_no_scale : Rs.bitAnd 1024 (GEOD_GEODESICSCALE (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2)) = 0
  decide

private theorem meridian_no_area : Rs.bitAnd 1024 (GEOD_AREA (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.shl 1 14) (Rs.shl 1 4)) = 0
  decide

private theorem meridian_no_redl : Rs.bitAnd 1024 (GEOD_REDUCEDLENGTH (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2)) = 0
  decide

private theorem meridian_has_dist : Rs.bitAnd 1024 (GEOD_DISTANCE (α := ℝ)) ≠ 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) ≠ 0
  decide

private theorem horner3_at_zero (p : Array ℝ) : polyvalx 3 p 0 = Rs.idx p 3 := by
  unfold polyvalx
  have h0 : ¬ (3 : ℤ) < 0 := by omega
  simp only [h0, if_false, id_run, id_pure, id_bind]
  refine while_inv Rs.loopFuel _ _ (fun s => ∃ k : ℕ, k ≤ 3 ∧ s = (((k : ℤ) + 1), Rs.idx p k, (3 : ℤ) - k))
    (fun s => s.2.1 = Rs.idx p 3) (fun s => (s.2.2 + 1).toNat) ⟨0, by omega, rfl⟩ (by simp [Rs.loopFuel]) ?_
  rintro _ s ⟨k, hk, rfl⟩
  dsimp only
  by_cases h : (3 : ℤ) - k - 1 < 0
  · refine Or.inl ⟨_, if_pos h, ?_⟩
    have : k = 3 := by omega
    simp [this]
  · refine Or.inr ⟨_, if_neg h, ⟨k + 1, by omega, ?_⟩, by dsimp only; omega⟩
    refine Prod.ext (by push_cast; ring) (Prod.ext ?_ (by push_cast; ring))
    dsimp only
    rw [mul_zero, zero_add]
    congr 1

/-- On the sphere, asked for the distance and the reduced length, `lengths` answers the arc and its sine. -/
theorem lengths_mask3 (g : Geodesic ℝ) (sig12 s1 s2 : ℝ) (cb : ℝ × ℝ) :
    let r := (g.lengths 0 sig12 ⟨Real.sin s1, Real.cos s1, 1⟩ ⟨Real.sin s2, Real.cos s2, 1⟩ cb 3
      #[0, 0, 0, 0, 0, 0, 0]).1
    r.s12b = sig12 ∧ r.m12b = Real.sin (s2 - s1) := by
  intro r
  have w1 : Rs.bitAnd 3 (Rs.bitOr (Rs.bitOr (Rs.bitOr (WANT_M12B (α := ℝ)) (WANT_M0 (α := ℝ))) (WANT_M12 (α := ℝ)))
      (WANT_M21 (α := ℝ))) ≠ 0 := by show Rs.bitAnd 3 (Rs.bitOr (Rs.bitOr (Rs.bitOr 2 4) 8) 16) ≠ 0; decide
  have w2 : Rs.bitAnd 3 (WANT_S12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 3 1 ≠ 0; decide
  have w3 : Rs.bitAnd 3 (WANT_M12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 3 2 ≠ 0; decide
  have w4 : ¬ Rs.bitAnd 3 (Rs.bitOr (WANT_M12 (α := ℝ)) (WANT_M21 (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 3 (Rs.bitOr 8 16) ≠ 0; decide
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  have i4 (a b c d f : ℝ) : Rs.idx #[a, b, c, d, f] 4 = f := rfl
  have m : Int.tdiv (6 : ℤ) 2 = 3 := by decide
  have rg : (-(2 ^ 31) : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  have s0 : sq (0 : ℝ) = 0 := by simp [sq]
  have a2 : a2m1f (0 : ℝ) = 0 := by
    simp only [a2m1f, n, m, rg, and_self, if_true, Except.toOption, Option.getD_some, s0, horner3_at_zero,
      show (3 : ℤ) + 1 = 4 from rfl, i4, idx3, num_add, num_sub, num_div]
    norm_num
  have z7 : Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := rfl
  have c1 : c1f (0 : ℝ) #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by
    simp only [c1f, id_run, id_pure, fourier_zero]
  have c2 : c2f (0 : ℝ) #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by
    simp only [c2f, id_run, id_pure, fourier_zero]
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have er : r = (g.lengths 0 sig12 ⟨Real.sin s1, Real.cos s1, 1⟩ ⟨Real.sin s2, Real.cos s2, 1⟩ cb 3
      #[0, 0, 0, 0, 0, 0, 0]).1 := rfl
  unfold Geodesic.lengths at er
  simp only [id_run, id_pure, id_bind, w1, w2, w3, w4, decide_true, decide_false, or_true, Bool.false_eq_true,
    ↓reduceIte, zero_lit, z7, a1m1f_zero, a2, c1, c2, n, sin_series_zero, l1, num_add, num_mul, num_sub, num_div,
    sub_self, sub_zero, add_zero, zero_add, mul_zero, zero_mul, zero_div, ne_eq, not_false_eq_true] at er
  rw [er]
  refine ⟨by simp, ?_⟩
  simp [Real.sin_sub]; ring

set_option maxHeartbeats 4000000 in
/-- The inverse solution between two points of one meridian of a sphere, the first one the farther from the
equator: the arc is the difference of the latitudes. -/
theorem inverse_solution_meridian (g : Geodesic ℝ) (hf : g.f = 0) (hf1 : g.f1 = 1) (hn : g.n = 0) (hep : g.ep2 = 0)
    (lat1 lat2 lon1 lon2 : ℝ) (hd : (ang_diff lon1 lon2).1 = 0) (h1 : |lat1| < 90) (h21 : |lat2| < |lat1|)
    (hc1 : (tiny : ℝ) ≤ Real.cos (lat1 * (Real.pi / 180))) (hc2 : (tiny : ℝ) ≤ Real.cos (lat2 * (Real.pi / 180))) :
    let r := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
    let δ := |lat2 - lat1| * (Real.pi / 180)
    r.s12 = g.b * (if δ < 3 * tiny then 0 else δ) ∧ r.salp1 = 0 ∧ r.calp1 = (if lat1 < 0 then 1 else -1) ∧
      r.salp2 = 0 ∧ r.calp2 = (if lat1 < 0 then 1 else -1) := by
  intro r δ
  have ad : ang_diff lon1 lon2 = (0, 0) := Prod.ext hd (ang_diff_spec lon1 lon2).2.2
  have hp := Real.pi_pos
  obtain ⟨ls, hls⟩ : ∃ ls : ℝ, ls = if lat1 < 0 then 1 else -1 := ⟨_, rfl⟩
  have sign : (if lat1 < 0 then (1 : ℝ) else -1) = ls := hls.symm
  obtain ⟨p, ep⟩ : ∃ p, p = lat1 * ls := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = lat2 * ls := ⟨_, rfl⟩
  have pa : p = -|lat1| := by
    rw [ep, hls]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have qa : |q| = |lat2| := by rw [eq, hls]; split_ifs <;> simp
  have qp : q - p = |lat2 - lat1| := by
    have a : 0 ≤ q - p := by
      have := neg_abs_le q
      rw [qa] at this; rw [pa]; linarith
    rw [← abs_of_nonneg a, eq, ep, ← sub_mul, abs_mul]
    have : |ls| = 1 := by rw [hls]; split_ifs <;> norm_num
    rw [this, mul_one]
  obtain ⟨P, eP⟩ : ∃ P, P = p * (Real.pi / 180) := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = q * (Real.pi / 180) := ⟨_, rfl⟩
  have dQ : Q - P = δ := by rw [eQ, eP, ← sub_mul, qp]
  have d0 : 0 ≤ δ := by simp only [δ]; positivity
  have dpi : δ < Real.pi := by
    have a : |lat2 - lat1| < 180 := by
      have := abs_sub lat2 lat1
      linarith
    simp only [δ]; nlinarith
  have sd : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi d0 dpi.le
  have cP : Real.cos P = Real.cos (lat1 * (Real.pi / 180)) := by
    rw [eP, pa, neg_mul, Real.cos_neg, ← Real.cos_abs (lat1 * _), abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 180)]
  have cQ : Real.cos Q = Real.cos (lat2 * (Real.pi / 180)) := by
    rw [eQ, ← Real.cos_abs, ← Real.cos_abs (lat2 * _), abs_mul, abs_mul, qa]
  have mP : max (tiny : ℝ) (Real.cos P) = Real.cos P := max_eq_right (by rw [cP]; exact hc1)
  have mQ : max (tiny : ℝ) (Real.cos Q) = Real.cos Q := max_eq_right (by rw [cQ]; exact hc2)
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact Real.sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have cP0 : 0 < Real.cos P := by rw [cP]; exact lt_of_lt_of_le t0 hc1
  have cQ0 : 0 < Real.cos Q := by rw [cQ]; exact lt_of_lt_of_le t0 hc2
  have sP : Real.sin P ≤ 0 := by
    have a : |lat1| * (Real.pi / 180) ≤ Real.pi := by nlinarith [abs_nonneg lat1]
    rw [eP, pa, neg_mul, Real.sin_neg]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ |lat1| * (Real.pi / 180)) a
    linarith
  have s1 := Real.sin_sq_add_cos_sq P
  have s2 := Real.sin_sq_add_cos_sq Q
  have nP : norm2 (Real.sin P) (Real.cos P) = (Real.sin P, Real.cos P) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, s1, Real.sqrt_one, div_one]
  have nQ : norm2 (Real.sin Q) (Real.cos Q) = (Real.sin Q, Real.cos Q) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, s2, Real.sqrt_one, div_one]
  have pP : sincosdx p = (Real.sin P, Real.cos P) := by rw [sincosdx_eq, eP]
  have pQ : sincosdx q = (Real.sin Q, Real.cos Q) := by rw [sincosdx_eq, eQ]
  have sig : Complex.arg ⟨Real.cos P * Real.cos Q + Real.sin P * Real.sin Q,
      max 0 (Real.cos P * Real.sin Q - Real.sin P * Real.cos Q)⟩ = δ := by
    have a : Real.cos P * Real.cos Q + Real.sin P * Real.sin Q = Real.cos δ := by
      rw [← dQ, Real.cos_sub]; ring
    have b : Real.cos P * Real.sin Q - Real.sin P * Real.cos Q = Real.sin δ := by
      rw [← dQ, Real.sin_sub]; ring
    have e : (⟨Real.cos δ, Real.sin δ⟩ : ℂ) = Complex.cos δ + Complex.sin δ * Complex.I := by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im]
    rw [a, b, max_eq_right sd, e, Complex.arg_cos_add_sin_mul_I ⟨by linarith, dpi.le⟩]
  have len := lengths_mask3 g δ P Q (Real.cos P, Real.cos Q)
  rw [dQ] at len
  obtain ⟨len1, len2⟩ := len
  have isNeg (x : ℝ) : Num.isSignNegative x = decide (x < 0) := rfl
  have lf1 : lat_fix lat1 = lat1 := lat_fix_abs lat1 h1.le
  have lf2 : lat_fix lat2 = lat2 := lat_fix_abs lat2 (le_trans h21.le h1.le)
  have q90 : (QD : ℝ) = 90 := by simp [QD]; norm_num
  have dg : (DEGREE : ℝ) = Real.pi / 180 := by simp [DEGREE, HD]; norm_num
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have c0 : ¬ (0 : ℝ) < 0 := lt_irrefl _
  have c5 : ¬ (1 : ℝ) < 0 := by norm_num
  have sw : ¬ |lat1| < |lat2| := not_lt.mpr h21.le
  have sc : sincosde (0 : ℝ) 0 = (0, 1) := by rw [sincosde_eq]; simp
  have z7 : Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := rfl
  have m3 : Rs.bitOr (WANT_S12B (α := ℝ)) (WANT_M12B (α := ℝ)) = 3 := by
    show Rs.bitOr 1 2 = 3; decide
  have sq1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have mer : ¬ p = -90 ∨ True := Or.inr trivial
  have cne : ¬ Real.cos Q = Real.cos P := by
    intro hc
    have a : |Q| = |P| := by
      have i (x : ℝ) (hx : |x| ≤ 90) : |x * (Real.pi / 180)| ∈ Set.Icc 0 Real.pi := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 180)]
        exact ⟨by positivity, by nlinarith [abs_nonneg x]⟩
      have pl : |p| ≤ 90 := by rw [pa, abs_neg, abs_abs]; exact h1.le
      have ql : |q| ≤ 90 := by rw [qa]; exact le_trans h21.le h1.le
      refine Real.injOn_cos (by rw [eQ]; exact i q ql) (by rw [eP]; exact i p pl) ?_
      rwa [Real.cos_abs, Real.cos_abs]
    rw [eQ, eP, abs_mul, abs_mul, qa, pa, abs_neg, abs_abs] at a
    exact h21.ne (mul_right_cancel₀ (abs_pos.mpr (by positivity : Real.pi / 180 ≠ 0)).ne' a)
  have sne : ¬ |Real.sin Q| = -Real.sin P := by
    intro a
    refine cne ?_
    have b : Real.sin Q ^ 2 = Real.sin P ^ 2 := by rw [← sq_abs, a]; ring
    exact (pow_left_inj₀ cQ0.le cP0.le two_ne_zero).mp (by linarith)
  have inner : (δ < 3.0 * tiny ∨ δ < TOL0 ∧ (δ < 0 ∨ Real.sin δ < 0)) ↔ δ < 3 * tiny := by
    have a : ¬ δ < 0 := not_lt.mpr d0
    have b : ¬ Real.sin δ < 0 := not_lt.mpr sd
    rw [show (3.0 : ℝ) = 3 by norm_num]
    simp [a, b]
  have main : r.s12 = g.b * (if δ < 3 * tiny then 0 else δ) ∧ r.salp1 = 0 ∧ r.calp1 = ls ∧ r.salp2 = 0 ∧
      r.calp2 = ls := by
    have er : r = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := rfl
    unfold Geodesic.inverse_solution at er
    simp only [id_run, id_pure, id_bind, meridian_outmask_eq, meridian_no_scale, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte] at er
    simp only [ad, isNeg, decide_eq_true_eq, l1, c0, num_mul, zero_mul, sc, lf1, lf2, ang_round_eq, num_abs, num_lt,
      num_isNan, sw, or_self, c5, decide_false, Bool.false_eq_true, ↓reduceIte] at er
    simp only [isNeg, decide_eq_true_eq, sign, num_lt, c5, num_mul, ← ep, ← eq, pP, pQ, hf1, mul_one, nP, nQ, num_max,
      mP, mQ, num_neg, num_eq, zero_lit, decide_true, Bool.or_true, ↓reduceIte] at er
    simp only [cne, sne, decide_false, Bool.false_eq_true, ↓reduceIte, ite_self] at er
    simp only [hep, hn, zero_mul, add_zero, num_add, num_sqrt, sq1, num_mul, mul_one, one_mul, m3, z7, num_atan2,
      num_max, num_sub, sig, len1, len2, ge_iff_le, num_le, num_lt, sd, or_true, ↓reduceIte] at er
    simp only [inner, decide_true, not_true_eq_false, not_false_eq_true, false_and, ↓reduceIte, meridian_no_area, meridian_no_redl, meridian_has_dist, ne_eq] at er
    rw [er]
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [num_add, num_mul, zero_add, zero_mul, one_mul, mul_one]
    all_goals ring
  obtain ⟨m1, m2, m3', m4, m5⟩ := main
  exact ⟨m1, m2, by rw [m3', hls], m4, by rw [m5, hls]⟩

end ProjModel.Gen.geodesic.FullF1
