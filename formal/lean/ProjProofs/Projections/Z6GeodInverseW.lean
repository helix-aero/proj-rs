import ProjProofs.Projections.Z6GeodInverseV

/-! # `geodesic`: `inverse` to a pole, then `direct` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

attribute [local irreducible] Geodesic.lambda12 Geodesic.lengths Geodesic.inverse_start in
set_option maxHeartbeats 8000000 in
/-- What `inverse_solution` answers to a pole. -/
theorem z6_solution_pole (g : Geodesic ℝ) (lat1 lon1 lat2 lon2 d κ S s2 c2 x2 y2 : ℝ) (l : Lengths ℝ) (h1 : |lat1| ≤ 90)
    (h2 : |lat2| ≤ 90) (c : |lat1| < |lat2|)
    (hd : (ang_diff lon1 lon2).1 = d) (hc : cos (|d| * (π / 180)) = κ) (hp : lat2 * south lat1 lat2 = -90)
    (e2 : sincosdx (lat1 * south lat1 lat2) = (x2, y2)) (x1 s1 : ℝ) (e1 : sincosdx (-90 : ℝ) = (x1, 0)) (hs1 : s1 = -1)
    (n1 : norm2 (x1 * g.f1) 0 = (s1, 0)) (n2 : norm2 (x2 * g.f1) y2 = (s2, c2)) (m2 : max (tiny : ℝ) c2 = c2) (c21 : c2 ≠ tiny) (t1 : (tiny : ℝ) < 1)
    (hS : S = Complex.arg ⟨κ * tiny * c2 + s1 * s2, max 0 (κ * tiny * s2 - s1 * c2)⟩)
    (hl : l = (g.lengths g.n S ⟨s1, κ * tiny, √(1 + g.ep2 * (s1 * s1))⟩ ⟨s2, c2, √(1 + g.ep2 * (s2 * s2))⟩ (tiny, c2) 3 #[0, 0, 0, 0, 0, 0, 0]).1)
    (l1 : 0 ≤ l.s12b) (l2 : 0 ≤ l.m12b) :
    let sol := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
    let W : ℝ := if d < 0 then -1 else 1
    sol.s12 = (if S < 3 * tiny then 0 else l.s12b) * g.b ∧ sol.salp1 = 0 * W ∧ sol.calp1 = -(1 * south lat1 lat2) := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := z6_masks
  have ad : ang_diff lon1 lon2 = (d, 0) := Prod.ext hd (ang_diff_spec lon1 lon2).2.2
  have isNeg (x : ℝ) : Num.isSignNegative x = decide (x < 0) := rfl
  have isNan (x : ℝ) : Num.isNan x = false := rfl
  have lf1 := x3_d_lat_fix lat1 h1
  have lf2 := x3_d_lat_fix lat2 h2
  have q90 : (QD : ℝ) = 90 := by simp [QD]; norm_num
  have dg : (DEGREE : ℝ) = Real.pi / 180 := by simp [DEGREE, HD]; norm_num
  have sc : sincosde |d| 0 = (sin (|d| * (π / 180)), cos (|d| * (π / 180))) := by rw [sincosde_eq, add_zero]
  have l4 : (-1.0 : ℝ) = -1 := by norm_num
  have ab : d * (if d < 0 then -1 else 1) = |d| := by
    split_ifs with w
    · rw [abs_of_neg w]; ring
    · rw [abs_of_nonneg (not_lt.mp w)]; ring
  have z7 : Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := rfl
  have sq' (x : ℝ) : Gen.geodesic.sq x = x * x := by simp [Gen.geodesic.sq]
  have mx' (x y : ℝ) : Num.max x y = max x y := rfl
  have c5 : ¬ (1 : ℝ) < 0 := by norm_num
  have three : (3.0 : ℝ) = 3 := by norm_num
  have acc : (S < tol2 ∨ l.m12b ≥ 0) = True := eq_true (Or.inr l2)
  have l1' : (l.s12b < 0 ∨ l.m12b < 0) = False := eq_false (not_or.mpr ⟨not_lt.mpr l1, not_lt.mpr l2⟩)
  have c6 : (-1 : ℝ) < 0 := by norm_num
  intro sol W
  have hsol : sol = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := rfl
  clear_value sol
  simp only [W]
  clear W
  have undo (x w : ℝ) : x * (-1 * (w * -1)) = x * w ∧ x * (-1 * w) = -(x * w) := ⟨by ring, by ring⟩
  have m1 : max (tiny : ℝ) 0 = tiny := max_eq_left z6_tiny.1.le
  have fr : far lat1 lat2 = lat2 := if_pos c
  have so : (if lat2 < 0 then (1 : ℝ) else -1) = south lat1 lat2 := by unfold south; rw [fr]
  have x : (tiny : ℝ) < -s1 := by rw [hs1, neg_neg]; exact t1
  unfold Geodesic.inverse_solution at hsol
  simp only [id_run, id_pure, id_bind, w1, w2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ad, lf1, lf2, ang_round_eq,
    isNeg, isNan, or_false, num_abs, num_lt, num_mul, c, zero_lit, one_lit, l4, c5, c6, decide_eq_true_eq, so, hp, mul_zero, zero_mul, ab, sc, e1, e2,
        n1, n2,
    mx', m1, m2, num_eq, num_copysign, num_neg, q90, Bool.or_false, w3, w4, w5, w6, and_false, false_and, not_false_eq_true,
    num_add, num_sqrt, num_sub, sq', dg, z7, hc, or_true, true_or, Bool.or_true, Bool.true_or, decide_true, num_atan2, one_mul, add_zero, three,
        if_pos x, if_neg c21,
    ← hS, ← hl, acc, l1'] at hsol
  rw [hsol]
  simp only [zero_add, one_mul, undo, true_and, and_self]
  split_ifs <;> simp

/-- A series of six terms at the corner of a pole. -/
theorem z6_series_corner {x : ℝ} (hx : |x| ≤ 1) (c0 k1 k2 k3 k4 k5 k6 : ℝ) (h1 : |k1| ≤ 1) (h2 : |k2| ≤ 1) (h3 : |k3| ≤ 1) (h4 : |k4| ≤ 1)
    (h5 : |k5| ≤ 1) (h6 : |k6| ≤ 1) : |sin_series (-1) x #[c0, k1, k2, k3, k4, k5, k6] (N_SERIES (α := ℝ))| ≤ 400 * |x| := by
  obtain ⟨ar, har⟩ : ∃ ar, ar = 2 * (x - -1) * (x + -1) := ⟨_, rfl⟩
  have A : |ar| ≤ 2 := by
    obtain ⟨a, b⟩ := abs_le.mp hx
    rw [har, abs_le]; constructor <;> nlinarith only [a, b, sq_nonneg x, mul_nonneg (show 0 ≤ 1 + x by linarith) (show 0 ≤ 1 - x by linarith)]
  have e : sin_series (-1) x #[c0, k1, k2, k3, k4, k5, k6] (N_SERIES (α := ℝ)) =
      2 * -1 * x * (ar * (ar * (ar * (ar * (ar * k6 + k5) - k6 + k4) - (ar * k6 + k5) + k3) - (ar * (ar * k6 + k5) - k6 + k4) + k2) -
        (ar * (ar * (ar * k6 + k5) - k6 + k4) - (ar * k6 + k5) + k3) + k1) := by
    have six : (N_SERIES (α := ℝ)) = 6 := rfl
    have r : (Rs.rangeI 0 (Int.tdiv 6 2)).toList = [0, 1, 2] := by simp [Rs.rangeI, List.range_succ]
    have b6 : ¬ Rs.bitAnd 6 1 = 1 := by decide
    have two : (2.0 : ℝ) = 2 := by norm_num
    unfold sin_series
    simp only [six, zero_lit, two, num_mul, num_sub, num_add, ← har, b6, ↓reduceIte, ← Array.forIn_toList, r, List.forIn_cons, List.forIn_nil]
    simp [Rs.idx, Id.run, bind, pure]
  have step (u v w : ℝ) (U V : ℝ) (hu : |u| ≤ U) (hv : |v| ≤ V) (hw : |w| ≤ 1) : |ar * u - v + w| ≤ 2 * U + V + 1 := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ hv)) hw)
    rw [abs_mul]; exact mul_le_mul A hu (abs_nonneg _) (by norm_num)
  have s1 := step k6 0 k5 1 0 h6 (by simp) h5
  rw [sub_zero] at s1
  have s2 := step _ _ k4 _ _ s1 h6 h4
  have s3 := step _ _ k3 _ _ s2 s1 h3
  have s4 := step _ _ k2 _ _ s3 s2 h2
  have s5 := step _ _ k1 _ _ s4 s3 h1
  rw [e, abs_mul, show |2 * -1 * x| = 2 * |x| by rw [abs_mul]; norm_num]
  have := mul_le_mul_of_nonneg_left s5 (show 0 ≤ 2 * |x| by positivity)
  norm_num at this ⊢
  linarith [abs_nonneg x]

theorem z6_coef_small {e : ℝ} (he : |e| ≤ 1 / 100) (l : ℕ) (hl : l < 6) : |C1 e (l + 1)| ≤ 1 ∧ |C2 e (l + 1)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := z6_coefs he
  have pick (C : ℕ → ℝ) (h : ∑ l ∈ Finset.range 6, |C (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2) ≤ 12 / 1000) : |C (l + 1)| ≤ 1 := by
    have a := (Finset.single_le_sum (f := fun l => |C (l + 1)| * (((l + 1 : ℕ) : ℝ) * 2)) (fun i _ => by positivity)
        (Finset.mem_range.mpr hl)).trans h
    have b : (2 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * 2 := by push_cast; have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
    have := mul_le_mul_of_nonneg_left b (abs_nonneg (C (l + 1)))
    linarith
  exact ⟨pick _ h1, pick _ h2⟩

set_option maxHeartbeats 1000000 in
/-- The length and the reduced length that `lengths` answers from a pole. -/
theorem z6_lengths_pole (g : Geodesic ℝ) {e x σ t2 d1 d2 : ℝ} (he : |e| ≤ 1 / 100) (hx : |x| ≤ 1e-100) (σ0 : 0 ≤ σ) (σ1 : σ ≤ π)
    (near : |σ - (t2 + π / 2)| ≤ 1e-99) (cb : ℝ × ℝ) (dp : 1 / 2 ≤ d1) (dq : |d2| ≤ 2) (c2 : 1e-20 ≤ cos t2) :
    let l := (g.lengths e σ ⟨-1, x, d1⟩ ⟨sin t2, cos t2, d2⟩ cb 3 #[0, 0, 0, 0, 0, 0, 0]).1
    |l.s12b - (seriesLength e t2 - seriesLength e (-(π / 2)))| ≤ 1e-90 ∧ 0 ≤ l.m12b := by
  obtain ⟨-, c0, hC⟩ := z6_c1f_seven e (c := #[0, 0, 0, 0, 0, 0, 0]) rfl
  obtain ⟨c0', hC'⟩ := z6_c2f_seven e (c := Array.replicate (Int.toNat (NC (α := ℝ))) (0.0 : ℝ)) rfl
  have w1 : Rs.bitAnd 3 (Rs.bitOr (Rs.bitOr (Rs.bitOr (WANT_M12B (α := ℝ)) (WANT_M0 (α := ℝ))) (WANT_M12 (α := ℝ)))
      (WANT_M21 (α := ℝ))) ≠ 0 := by show Rs.bitAnd 3 (Rs.bitOr (Rs.bitOr (Rs.bitOr 2 4) 8) 16) ≠ 0; decide
  have w2 : Rs.bitAnd 3 (WANT_S12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 3 1 ≠ 0; decide
  have w3 : Rs.bitAnd 3 (WANT_M12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 3 2 ≠ 0; decide
  have w4 : ¬ Rs.bitAnd 3 (Rs.bitOr (WANT_M12 (α := ℝ)) (WANT_M21 (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 3 (Rs.bitOr 8 16) ≠ 0; decide
  obtain ⟨e0, e1⟩ := abs_le.mp he
  have x1 : |x| ≤ 1 := hx.trans (by norm_num)
  obtain ⟨p, hp⟩ : ∃ p, p = sin_series (-1) x #[c0, C1 e 1, C1 e 2, C1 e 3, C1 e 4, C1 e 5, C1 e 6] (N_SERIES (α := ℝ)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = sin_series (-1) x #[c0', C2 e 1, C2 e 2, C2 e 3, C2 e 4, C2 e 5, C2 e 6] (N_SERIES (α := ℝ)) := ⟨_, rfl⟩
  have co := z6_coef_small he
  have P : |p| ≤ 400 * |x| := by
    rw [hp]; exact z6_series_corner x1 _ _ _ _ _ _ _ (co 0 (by norm_num)).1 (co 1 (by norm_num)).1 (co 2 (by norm_num)).1 (co 3 (by norm_num)).1
      (co 4 (by norm_num)).1 (co 5 (by norm_num)).1
  have Q : |q| ≤ 400 * |x| := by
    rw [hq]; exact z6_series_corner x1 _ _ _ _ _ _ _ (co 0 (by norm_num)).2 (co 1 (by norm_num)).2 (co 2 (by norm_num)).2 (co 3 (by norm_num)).2
      (co 4 (by norm_num)).2 (co 5 (by norm_num)).2
  have A : 1 + a1m1f e = A1 e := ((x3_r_c1f e).resolve_right (by intro z; linarith)).2.2
  obtain ⟨-, -, A0, A2⟩ := x3_j_size he le_rfl t2
  have B2 : |a2m1f e| ≤ 102 / 10000 := by
    have e2 : e ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; gcongr
    have e4 : e ^ 4 ≤ (1 / 100) ^ 4 := by rw [← Even.pow_abs (by decide)]; gcongr
    have e6 : e ^ 6 ≤ (1 / 100) ^ 6 := by rw [← Even.pow_abs (by decide)]; gcongr
    have p2 : 0 ≤ e ^ 2 := by positivity
    have p4 : 0 ≤ e ^ 4 := by positivity
    have p6 : 0 ≤ e ^ 6 := by positivity
    rw [z6_a2m1f, abs_div, abs_of_pos (show 0 < 1 + e by linarith), div_le_iff₀ (by linarith), abs_le]
    constructor <;> linarith
  have corner (C : ℕ → ℝ) : series C (-(π / 2)) = 0 := by
    unfold series
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show ((l + 1 : ℕ) : ℝ) * (2 * (-(π / 2))) = ((-(l + 1 : ℕ) : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi, mul_zero]
  have b1 := z6_series_slow (z6_coefs he).1 (-(π / 2)) t2
  have b2 := z6_series_slow (z6_coefs he).2 (-(π / 2)) t2
  rw [corner, sub_zero, sub_neg_eq_add] at b1 b2
  have pl := pi_lt_d2
  have T : |t2 + π / 2| ≤ 3.2 := by
    have h1 := abs_le.mp near
    rw [abs_le]; norm_num at h1 pl ⊢; constructor <;> linarith [h1.1, h1.2]
  intro l
  have form : l.s12b = A1 e * (σ + (series (C1 e) t2 - p)) ∧ l.m12b = d2 * (x * sin t2) - d1 * (-1 * cos t2) - x * cos t2 *
      ((a1m1f e - a2m1f e) * σ + (A1 e * (series (C1 e) t2 - p) - (1 + a2m1f e) * (series (C2 e) t2 - q))) := by
    have hl : l = (g.lengths e σ ⟨-1, x, d1⟩ ⟨sin t2, cos t2, d2⟩ cb 3 #[0, 0, 0, 0, 0, 0, 0]).1 := rfl
    clear_value l
    unfold Geodesic.lengths at hl
    simp only [id_run, id_pure, id_bind, w1, w2, w3, w4, decide_true, decide_false, or_true, Bool.false_eq_true,
      ↓reduceIte, hC, hC', x3_r_series, one_lit, num_add, num_mul, num_sub, ne_eq, not_false_eq_true, A, ← hp, ← hq] at hl
    rw [hl]; exact ⟨rfl, rfl⟩
  have hx' := abs_nonneg x
  constructor
  · rw [form.1]
    have : A1 e * (σ + (series (C1 e) t2 - p)) - (seriesLength e t2 - seriesLength e (-(π / 2))) = A1 e * ((σ - (t2 + π / 2)) - p) := by
      unfold seriesLength; rw [corner]; ring
    rw [this, abs_mul, abs_of_pos (show 0 < A1 e by linarith)]
    have h1 := (abs_sub (σ - (t2 + π / 2)) p).trans (add_le_add near P)
    have h2 := mul_le_mul A2 h1 (abs_nonneg _) (by norm_num)
    refine h2.trans ?_
    norm_num at hx ⊢; linarith
  · rw [form.2]
    obtain ⟨J, hJ⟩ : ∃ J, J = (a1m1f e - a2m1f e) * σ + (A1 e * (series (C1 e) t2 - p) - (1 + a2m1f e) * (series (C2 e) t2 - q)) := ⟨_, rfl⟩
    rw [← hJ]
    have B := abs_le.mp B2
    have P1 : |p| ≤ 1 := P.trans (by norm_num at hx ⊢; linarith)
    have Q1 : |q| ≤ 1 := Q.trans (by norm_num at hx ⊢; linarith)
    have S1 : |series (C1 e) t2| ≤ 1 := b1.trans (by linarith)
    have S2 : |series (C2 e) t2| ≤ 1 := b2.trans (by linarith)
    have hA : a1m1f e = A1 e - 1 := by linarith
    have J1 : |J| ≤ 10 := by
      rw [hJ]
      refine (abs_add_le _ _).trans ((add_le_add (b := 1) ?_ ((abs_sub _ _).trans (add_le_add (b := 4) (d := 4) ?_ ?_))).trans (by norm_num))
      · rw [abs_mul, abs_of_nonneg σ0]
        have : |a1m1f e - a2m1f e| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
        have := mul_le_mul this σ1 σ0 (by norm_num)
        norm_num at pl; linarith
      · rw [abs_mul]
        have := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩ : |A1 e| ≤ 2) ((abs_sub _ _).trans (add_le_add S1 P1)) (abs_nonneg _) (by norm_num)
        linarith
      · rw [abs_mul]
        have := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩ : |1 + a2m1f e| ≤ 2) ((abs_sub _ _).trans (add_le_add S2 Q1)) (abs_nonneg _)
            (by norm_num)
        linarith
    have k1 : |d2 * (x * sin t2)| ≤ 2 * 1e-100 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul dq ((mul_le_of_le_one_right hx' (abs_sin_le_one _)).trans hx) (by positivity) (by norm_num)
    have k2 : |x * cos t2 * J| ≤ 1e-100 * 10 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul ((mul_le_of_le_one_right hx' (abs_cos_le_one _)).trans hx) J1 (abs_nonneg _) (by norm_num)
    have k3 := mul_le_mul dp c2 (by norm_num) (by linarith)
    have k1 := (abs_le.mp k1).1
    have k2 := (abs_le.mp k2).2
    norm_num at k1 k2 k3 ⊢
    linarith

/-- `direct` along a meridian to a pole, the latitude. -/
theorem z6_direct_pole (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 q s δ ε : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hε : ε = 1 ∨ ε = -1)
    (hz : sin (azi1 * (π / 180)) = 0) (hq : cos (azi1 * (π / 180)) = q)
    (h : Mer f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) q ε 0 1 s δ) (δ1 : δ ≤ 1 / 1000) :
    |((g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 - ε * 90) * (π / 180)| ≤ 250 * |f / (2 - f)| ^ 7 + 2 * δ + 1e-98 := by
  obtain ⟨t1, t2, e1, e2, e3, e4, e5, e6⟩ := h
  rw [zero_mul] at e4
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have small := z6_third_small hf
  obtain ⟨t0, t00⟩ := z6_tiny
  obtain ⟨e, he⟩ : ∃ e, e = f / (2 - f) := ⟨_, rfl⟩
  have key := z6_direct_meridian g a f hg ha hf lat1 lon1 azi1 s t1 hl hc hz e1.symm (by rw [hq, e2])
  simp only [z6_third_flat hf] at key
  rw [← he] at key e6 small ⊢
  have A2 := (x3_j_size le_rfl small t1).2.2.1
  have A0 : 0 < A1 e := by linarith
  have δ0 := (abs_nonneg _).trans e6
  have tau : |t1 + series (C1 e) t1 + s / A1 e - (t2 + series (C1 e) t2)| ≤ 100 / 99 * δ := by
    have : t1 + series (C1 e) t1 + s / A1 e - (t2 + series (C1 e) t2) = (s - (seriesLength e t2 - seriesLength e t1)) / A1 e := by
      unfold seriesLength; field_simp; ring
    rw [this, abs_div, abs_of_pos A0, div_le_iff₀ A0]
    nlinarith
  have back := z6_arc_back le_rfl small tau
  obtain ⟨u, hu⟩ : ∃ u, u = t1 + series (C1 e) t1 + s / A1 e + series (C1p e) (t1 + series (C1 e) t1 + s / A1 e) := ⟨_, rfl⟩
  rw [← hu] at back key
  have n0 : 0 ≤ |e| ^ 7 := by positivity
  have n1 : |e| ^ 7 ≤ (1 / 100) ^ 7 := by gcongr
  have out : ∃ x0, 0 < x0 ∧ |(x0 - |cos u|)| ≤ 1e-99 ∧ (g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 = atan2dx (sin u) ((1 - f) * x0) := by
    by_cases cu : cos u = 0
    · refine ⟨tiny, t0, ?_, key.1 cu⟩
      rw [cu, abs_zero, sub_zero, abs_of_pos t0]; exact t00.trans (by norm_num)
    · exact ⟨|cos u|, abs_pos.mpr cu, by rw [sub_self, abs_zero]; norm_num, (key.2 cu).1⟩
  obtain ⟨x0, x1, x2, x3⟩ := out
  have cu := (abs_cos_sub_cos_le u t2).trans back
  rw [e4, sub_zero] at cu
  have su := abs_le.mp ((abs_sin_sub_sin_le u t2).trans back)
  rw [e3] at su
  have X : x0 ≤ 240 * |e| ^ 7 + 105 / 100 * (100 / 99 * δ) + 1e-99 := by have := (abs_le.mp x2).2; linarith
  have Su : 99 / 100 ≤ ε * sin u := by rcases hε with h | h <;> rw [h] at su ⊢ <;> norm_num at n1 ⊢ <;> linarith [su.1, su.2]
  have εε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have gx : 0 < (1 - f) * x0 := mul_pos g0 x1
  have val : arctan (sin u / ((1 - f) * x0)) = ε * (π / 2 - arctan ((1 - f) * x0 / (ε * sin u))) := by
    have h1 : 0 < ε * sin u / ((1 - f) * x0) := div_pos (by linarith) gx
    have h2 := arctan_inv_of_pos h1
    rw [inv_div] at h2
    rw [h2, sub_sub_cancel]
    rcases hε with h | h <;> rw [h]
    · simp
    · rw [show -1 * sin u / ((1 - f) * x0) = -(sin u / ((1 - f) * x0)) by ring, arctan_neg]; ring
  rw [sub_mul, x3, z6_atan2dx_right gx, val, show ε * (π / 2 - arctan ((1 - f) * x0 / (ε * sin u))) - ε * 90 * (π / 180) =
    -(ε * arctan ((1 - f) * x0 / (ε * sin u))) by ring, abs_neg, abs_mul, show |ε| = 1 by rcases hε with h | h <;> rw [h] <;> norm_num, one_mul]
  have y0 : 0 ≤ (1 - f) * x0 / (ε * sin u) := div_nonneg gx.le (by linarith)
  rw [abs_of_nonneg (arctan_nonneg.mpr y0)]
  refine (arctan_le_self y0).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h1 := mul_le_mul (show 1 - f ≤ 101 / 100 by linarith) X x1.le (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left Su (show 0 ≤ 250 * |e| ^ 7 + 2 * δ + 1e-98 by positivity)
  norm_num at h1 h2 ⊢
  linarith

set_option maxHeartbeats 1000000 in
/-- **`inverse` to a pole, then `direct`**: from a place whose reduced latitude has a cosine of `1e-20` or more, whatever the longitude given with the
pole, `direct` over the answer of `inverse` answers the latitude of the pole within `250 |n|^7 + 1e-89` rad. -/
theorem z6_pole_there_and_back (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (gn : g.n = f / (2 - f)) (ha : 0 < a) (hf : |f| ≤ 1 / 100)
    (lat1 lon1 lat2 lon2 : ℝ) (h1 : |lat1| < 90) (h2 : |lat2| = 90) (c1 : 1e-20 ≤ cosReduced (1 - f) lat1)
    (s az la lo : ℝ) (there : g.inverse lat1 lon1 lat2 lon2 = (s, az)) (again : g.direct lat1 lon1 az s = (la, lo)) :
    0 ≤ s ∧ |(la - lat2) * (π / 180)| ≤ 250 * |f / (2 - f)| ^ 7 + 1e-89 := by
  have pp := pi_pos
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  obtain ⟨t0, t1⟩ := z6_tiny
  have tt : (tiny : ℝ) ≤ 1e-100 := by norm_num at t1 ⊢; linarith
  have c : |lat1| < |lat2| := by rw [h2]; exact h1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = south lat1 lat2 := ⟨_, rfl⟩
  have fr : far lat1 lat2 = lat2 := if_pos c
  have sg : (σ = 1 ∧ lat2 = -90) ∨ (σ = -1 ∧ lat2 = 90) := by
    rw [hσ]; unfold south; rw [fr]
    rcases abs_eq (by norm_num) |>.mp h2 with h | h <;> rw [h]
    · right; norm_num
    · left; norm_num
  have σs : σ = 1 ∨ σ = -1 := sg.imp And.left And.left
  have σσ : σ * σ = 1 := by rcases σs with h | h <;> rw [h] <;> norm_num
  have hp : lat2 * σ = -90 := by rcases sg with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
  have e90 : sincosdx (-90 : ℝ) = (-1, 0) := by
    rw [x3_d_sincosdx_eq, show (-90 : ℝ) * (π / 180) = -(π / 2) by ring, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two]
  have n1 : norm2 (-1 * g.f1) 0 = (-1, (0 : ℝ)) := by
    rw [hg.axes]
    simp only [norm2, id_run, id_pure, num_hypot, num_div]
    rw [show (-1 * (1 - f)) ^ 2 + (0 : ℝ) ^ 2 = (1 - f) ^ 2 by ring, sqrt_sq g0.le]
    rw [zero_div, show -1 * (1 - f) / (1 - f) = -1 by field_simp]
  obtain ⟨rN1, rN2⟩ := z6_reduced_sign σs (1 - f) lat1
  obtain ⟨S, hS⟩ : ∃ S, S = σ * sinReduced (1 - f) lat1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = cosReduced (1 - f) lat1 := ⟨_, rfl⟩
  have n2 : norm2 (sin (lat1 * σ * (π / 180)) * g.f1) (cos (lat1 * σ * (π / 180))) = (S, C) := by
    rw [z6_reduced_norm, hg.axes, rN1, rN2, hS, hC]
  have u2 : C ^ 2 + S ^ 2 = 1 := by rw [hS, hC, mul_pow, pow_two σ, σσ, one_mul]; exact x3_d_reduced_one g0.ne'
  rw [← hC] at c1
  have C0 : 0 < C := lt_of_lt_of_le (by norm_num) c1
  have ct : tiny < C := by norm_num at tt c1; linarith
  have Sb : -1 ≤ S ∧ S ≤ 1 := abs_le.mp (by rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg C])
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = arcsin S := ⟨_, rfl⟩
  have st2 : sin t2 = S := by rw [ht2]; exact sin_arcsin Sb.1 Sb.2
  have ct2 : cos t2 = C := by rw [ht2, cos_arcsin, show 1 - S ^ 2 = C ^ 2 by linarith, sqrt_sq C0.le]
  have tb : -(π / 2) ≤ t2 ∧ t2 ≤ π / 2 := by rw [ht2]; exact ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
  obtain ⟨d, hd⟩ : ∃ d, (ang_diff lon1 lon2).1 = d := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, cos (|d| * (π / 180)) = κ := ⟨_, rfl⟩
  have κ1 : |κ| ≤ 1 := by rw [← hκ]; exact abs_cos_le_one _
  obtain ⟨x, hx⟩ : ∃ x, x = κ * tiny := ⟨_, rfl⟩
  have xs : |x| ≤ 1e-100 := by rw [hx, abs_mul, abs_of_pos t0]; exact (mul_le_of_le_one_left t0.le κ1).trans tt
  obtain ⟨w, hw⟩ : ∃ w, w = Complex.arg ⟨κ * tiny * C + -1 * S, max 0 (κ * tiny * S - -1 * C)⟩ := ⟨_, rfl⟩
  have xS : |x * S| ≤ 1e-100 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr Sb)).trans xs
  have up : 0 < x * S + C := by have := (abs_le.mp xS).1; norm_num at this c1; linarith
  have w0 : 0 ≤ w := by rw [hw]; exact Complex.arg_nonneg_iff.mpr (le_max_left _ _)
  have w1 : w ≤ π := by rw [hw]; exact Complex.arg_le_pi _
  have near : |w - (t2 + π / 2)| ≤ 1e-99 := by
    have im : max 0 (κ * tiny * S - -1 * C) = x * S + C := by rw [← hx, max_eq_right (by linarith)]; ring
    rw [im, ← hx] at hw
    obtain ⟨b1, b2⟩ := x3_t_atan (x * S + C) (x * C + -1 * S) (Or.inr up.ne')
    rw [num_atan2, ← hw] at b1 b2
    obtain ⟨R, hR⟩ : ∃ R, R = √((x * C + -1 * S) ^ 2 + (x * S + C) ^ 2) := ⟨_, rfl⟩
    rw [← hR] at b1 b2
    have R0 : 0 < R := by rw [hR]; exact sqrt_pos.mpr (by positivity)
    rw [abs_sub_comm]
    have := z6_turn_apart (θ := t2 + π / 2) (θ' := w) (R := 1) (R' := R) (D := 2 * |x|) one_pos
      (abs_sub_le_iff.mpr ⟨by linarith [tb.1, tb.2], by linarith [tb.1, tb.2]⟩) (by positivity)
      (by
        rw [b1, b2, mul_div_cancel₀ _ R0.ne', mul_div_cancel₀ _ R0.ne', cos_add_pi_div_two, sin_add_pi_div_two, st2, ct2, mul_pow, sq_abs]
        have : (1 * -S - (x * C + -1 * S)) ^ 2 + (1 * C - (x * S + C)) ^ 2 = x ^ 2 := by linear_combination x ^ 2 * u2
        rw [this]; linarith [sq_nonneg x]) R0.le
    refine this.trans ?_
    have h3 := mul_le_mul pi_lt_four.le (show 2 * |x| / 1 ≤ 2 * 1e-100 by rw [div_one]; linarith) (by positivity) (by norm_num)
    exact h3.trans (by norm_num)
  have ep := z6_ep_small hf
  obtain ⟨l, hl⟩ : ∃ l, l = (g.lengths g.n w ⟨-1, κ * tiny, √(1 + g.ep2 * (-1 * -1))⟩ ⟨S, C, √(1 + g.ep2 * (S * S))⟩ (tiny, C) 3
    #[0, 0, 0, 0, 0, 0, 0]).1 := ⟨_, rfl⟩
  have es : |g.ep2| ≤ 1 / 2 := by rw [hg.second]; exact ep.trans (by norm_num; linarith)
  have es' := abs_le.mp es
  have S2 : S * S ≤ 1 := by nlinarith only [Sb.1, Sb.2]
  have small := z6_third_small hf
  have len := z6_lengths_pole g (e := g.n) (x := κ * tiny) (σ := w) (t2 := t2) (d1 := √(1 + g.ep2 * (-1 * -1))) (d2 := √(1 + g.ep2 * (S * S)))
    (by rw [gn]; exact small) (by rw [← hx]; exact xs) w0 w1 near (tiny, C) (le_sqrt_of_sq_le (by norm_num; linarith))
    (by
      rw [abs_of_nonneg (sqrt_nonneg _)]
      refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h3 := abs_le.mp (show |g.ep2 * (S * S)| ≤ 1 by
        rw [abs_mul, abs_of_nonneg (mul_self_nonneg S)]; exact mul_le_one₀ (es.trans (by norm_num)) (mul_self_nonneg S) S2)
      linarith) (by rw [ct2]; exact c1)
  rw [st2, ct2] at len
  simp only [← hl] at len
  obtain ⟨l1, l2⟩ := len
  rw [gn] at l1
  have grow := z6_length_grows (le_refl |f / (2 - f)|) small (-(π / 2)) t2 tb.1
  have big : 1e-21 ≤ t2 + π / 2 := by
    have : sin (t2 + π / 2) ≤ t2 + π / 2 := sin_le (by linarith [tb.1])
    rw [sin_add_pi_div_two, ct2] at this; norm_num at c1 ⊢; linarith
  have l10 : 0 ≤ l.s12b := by have := (abs_le.mp l1).1; norm_num at this big; linarith
  obtain ⟨q1, q2, q3⟩ := z6_solution_pole g lat1 lon1 lat2 lon2 d κ w S C _ _ l h1.le h2.le c hd hκ (by rw [← hσ]; exact hp)
    (by rw [← hσ]; exact x3_d_sincosdx_eq _) (-1) (-1) e90 rfl n1 n2 (max_eq_right ct.le) ct.ne' (by norm_num at tt ⊢; linarith) hw hl l10 l2
  rw [if_neg (by rw [not_lt]; have := (abs_le.mp near).1; norm_num at this big tt; linarith)] at q1
  rw [← hσ, one_mul] at q3
  rw [zero_mul] at q2
  obtain ⟨sol, hsol⟩ : ∃ sol, sol = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := ⟨_, rfl⟩
  have e : g.inverse lat1 lon1 lat2 lon2 = (sol.s12, atan2dx sol.salp1 sol.calp1) := by rw [hsol]; rfl
  rw [← hsol] at q1 q2 q3
  rw [there, Prod.mk.injEq, q2, q3] at e
  obtain ⟨y1, y2⟩ := z6_azimuth (x := 0) (y := -σ) (by rw [neg_sq, pow_two σ, σσ]; norm_num)
  rw [← e.2] at y1 y2
  have b0 : 0 < a * (1 - f) := mul_pos ha g0
  have sl : s / (a * (1 - f)) = l.s12b := by rw [e.1, q1, hg.polar, mul_div_cancel_right₀ _ b0.ne']
  have s0 : 0 ≤ s := by rw [e.1, q1, hg.polar]; exact mul_nonneg l10 b0.le
  have mer : Mer f (-1) 0 1 S C 1 (s / (a * (1 - f))) 1e-90 :=
    ⟨-(π / 2), t2, by rw [sin_neg, sin_pi_div_two], by rw [cos_neg, cos_pi_div_two]; ring, st2, by rw [ct2]; ring,
      abs_le.mpr ⟨by linarith [tb.1, tb.2], by linarith [tb.1, tb.2]⟩, by rw [sl]; exact l1⟩
  have mer' : Mer f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) (-σ) (-σ) 0 1 (s / (a * (1 - f))) 1e-90 := by
    rw [← hC]
    rcases σs with h | h
    · rw [hS, h, one_mul] at mer; rw [h]; simpa using mer.back (Or.inl rfl)
    · rw [hS, h] at mer; rw [h]; simpa using mer.south.back (Or.inl rfl)
  have key := z6_direct_pole g a f hg ha hf lat1 lon1 az (-σ) _ _ (-σ) h1.le (by rw [← hC]; exact ct.le)
      (by rcases σs with h | h <;> rw [h] <;> norm_num)
    y1 y2 mer' (by norm_num)
  rw [mul_div_cancel₀ _ b0.ne', again, show -σ * 90 = lat2 by rcases sg with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num] at key
  exact ⟨s0, key.trans (by norm_num; linarith)⟩

end ProjModel.Z6Geod
