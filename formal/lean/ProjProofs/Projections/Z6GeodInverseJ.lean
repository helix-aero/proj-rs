import ProjProofs.Projections.Z6GeodInverseI

/-! # `geodesic`: the inverse problem along a meridian, then the direct one -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

attribute [local irreducible] Geodesic.lambda12 Geodesic.lengths Geodesic.inverse_start in
set_option maxHeartbeats 8000000 in
theorem z6_solution_meridian (g : Geodesic ℝ) (lat1 lon1 lat2 lon2 d κ S s1 c1 s2 c2 x1 y1 x2 y2 : ℝ) (l : Lengths ℝ) (h1 : |lat1| ≤ 90)
    (h2 : |lat2| ≤ 90)
    (hd : (ang_diff lon1 lon2).1 = d) (hs : sin (|d| * (π / 180)) = 0) (hc : cos (|d| * (π / 180)) = κ) (hp : far lat1 lat2 * south lat1 lat2 ≠ -90)
    (e1 : sincosdx (far lat1 lat2 * south lat1 lat2) = (x1, y1)) (e2 : sincosdx (near lat1 lat2 * south lat1 lat2) = (x2, y2))
    (n1 : norm2 (x1 * g.f1) y1 = (s1, c1)) (n2 : norm2 (x2 * g.f1) y2 = (s2, c2)) (m1 : max (tiny : ℝ) c1 = c1) (m2 : max (tiny : ℝ) c2 = c2)
    (a1 : c2 = c1 → (if s2 < 0 then -|s1| else |s1|) = s2) (a2 : |s2| = -s1 → c1 = c2)
    (hS : S = Complex.arg ⟨κ * c1 * c2 + s1 * s2, max 0 (κ * c1 * s2 - s1 * c2)⟩)
    (hl : l = (g.lengths g.n S ⟨s1, κ * c1, √(1 + g.ep2 * (s1 * s1))⟩ ⟨s2, c2, √(1 + g.ep2 * (s2 * s2))⟩ (c1, c2) 3 #[0, 0, 0, 0, 0, 0, 0]).1)
    (l1 : 0 ≤ l.s12b) (l2 : 0 ≤ l.m12b) :
    let sol := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
    let W : ℝ := if d < 0 then -1 else 1
    sol.s12 = (if S < 3 * tiny then 0 else l.s12b) * g.b ∧
      (|lat1| < |lat2| → sol.salp1 = 0 * W ∧ sol.calp1 = -(1 * south lat1 lat2) ∧ sol.salp2 = 0 * W ∧
        sol.calp2 = -(κ * south lat1 lat2)) ∧
      (¬ |lat1| < |lat2| → sol.salp1 = 0 * W ∧ sol.calp1 = κ * south lat1 lat2 ∧ sol.salp2 = 0 * W ∧
        sol.calp2 = 1 * south lat1 lat2) := by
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
  by_cases c : |lat1| < |lat2|
  · have fr : far lat1 lat2 = lat2 := if_pos c
    have nr : near lat1 lat2 = lat1 := if_pos c
    have so : (if lat2 < 0 then (1 : ℝ) else -1) = south lat1 lat2 := by unfold south; rw [fr]
    rw [fr] at hp e1
    rw [nr] at e2
    unfold Geodesic.inverse_solution at hsol
    simp only [id_run, id_pure, id_bind, w1, w2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ad, lf1, lf2, ang_round_eq,
      isNeg, isNan, or_false, num_abs, num_lt, num_mul, c, zero_lit, one_lit, l4, c5, c6, decide_eq_true_eq, so, mul_zero, zero_mul, ab, sc, e1, e2,
          n1, n2,
      mx', m1, m2, num_eq, num_copysign, num_neg, q90, hp, hs, Bool.or_false, w3, w4, w5, w6, and_false, false_and, not_false_eq_true,
      num_add, num_sqrt, num_sub, sq', dg, z7, hc, or_true, Bool.or_true, decide_true, num_atan2, one_mul, add_zero, three] at hsol
    have pick : sol.s12 = (if S < 3 * tiny then 0 else l.s12b) * g.b ∧ sol.salp1 = 0 * (if d < 0 then -1 else 1) ∧
        sol.calp1 = -(1 * south lat1 lat2) ∧ sol.salp2 = 0 * (if d < 0 then -1 else 1) ∧ sol.calp2 = -(κ * south lat1 lat2) := by
      by_cases x : c1 < -s1
      · by_cases y : c2 = c1
        · simp only [if_pos x, if_pos y, a1 y, ← hS, ← hl, acc, l1', and_false, or_false, ↓reduceIte] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
          split_ifs <;> simp
        · simp only [if_pos x, if_neg y, ← hS, ← hl, acc, l1', and_false, or_false, ↓reduceIte] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
          split_ifs <;> simp
      · by_cases y : |s2| = -s1
        · have e := a2 y
          simp only [if_neg x, if_pos y] at hsol
          simp only [e] at hS hl hsol
          simp only [← hS, ← hl, acc, l1', and_false, or_false, ↓reduceIte] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self, e]
          split_ifs <;> simp
        · simp only [if_neg x, if_neg y, ← hS, ← hl, acc, l1', and_false, or_false, ↓reduceIte] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
          split_ifs <;> simp
    exact ⟨pick.1, fun _ => pick.2, fun h => absurd c h⟩
  · have fr : far lat1 lat2 = lat1 := if_neg c
    have nr : near lat1 lat2 = lat2 := if_neg c
    have so : (if lat1 < 0 then (1 : ℝ) else -1) = south lat1 lat2 := by unfold south; rw [fr]
    rw [fr] at hp e1
    rw [nr] at e2
    unfold Geodesic.inverse_solution at hsol
    simp only [id_run, id_pure, id_bind, w1, w2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ad, lf1, lf2, ang_round_eq,
      isNeg, isNan, or_false, num_abs, num_lt, num_mul, c, zero_lit, one_lit, l4, c5, c6, decide_eq_true_eq, so, mul_zero, zero_mul, ab, sc, e1, e2,
          n1, n2,
      mx', m1, m2, num_eq, num_copysign, num_neg, q90, hp, hs, Bool.or_false, w3, w4, w5, w6, and_false, false_and, not_false_eq_true,
      num_add, num_sqrt, num_sub, sq', dg, z7, hc, or_true, Bool.or_true, decide_true, num_atan2, one_mul, add_zero, three] at hsol
    have pick : sol.s12 = (if S < 3 * tiny then 0 else l.s12b) * g.b ∧ sol.salp1 = 0 * (if d < 0 then -1 else 1) ∧
        sol.calp1 = κ * south lat1 lat2 ∧ sol.salp2 = 0 * (if d < 0 then -1 else 1) ∧ sol.calp2 = 1 * south lat1 lat2 := by
      by_cases x : c1 < -s1
      · by_cases y : c2 = c1
        · simp only [if_pos x, if_pos y, a1 y, ← hS, ← hl, acc, l1', and_false, or_false, ↓reduceIte] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
          split_ifs <;> simp
        · simp only [if_pos x, if_neg y, ← hS, ← hl, acc, l1', and_false, or_false, ↓reduceIte] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
          split_ifs <;> simp
      · by_cases y : |s2| = -s1
        · have e := a2 y
          simp only [if_neg x, if_pos y] at hsol
          simp only [e] at hS hl hsol
          simp only [← hS, ← hl, acc, l1', and_false, or_false, ↓reduceIte] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self, e]
          split_ifs <;> simp
        · simp only [if_neg x, if_neg y, ← hS, ← hl, acc, l1', and_false, or_false, ↓reduceIte] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
          split_ifs <;> simp
    exact ⟨pick.1, fun h => absurd h c, fun _ => pick.2⟩

/-- The latitude that a line answers when it ends exactly at a pole. -/
def AtPole (L : GeodesicLine ℝ) (s la : ℝ) : Prop :=
  let t := s / (L.b * (1.0 + L.a1m1))
  let sig := t - (-(sin_series (L.stau1 * cos t + L.ctau1 * sin t) (L.ctau1 * cos t - L.stau1 * sin t) L.c1pa
    (N_SERIES (α := ℝ))) - L.b11)
  let ssig2 := L.ssig1 * cos sig + L.csig1 * sin sig
  let csig2 := L.csig1 * cos sig - L.ssig1 * sin sig
  √(L.salp0 ^ 2 + (L.calp0 * csig2) ^ 2) = 0 → la = atan2dx (L.calp0 * ssig2) (L.f1 * tiny)

set_option maxHeartbeats 800000 in
theorem z6_direct_at_pole (g : Geodesic ℝ) (lat1 lon1 azi1 s : ℝ) (hf : ¬ (0.01 : ℝ) < |g.f|) :
    AtPole (GeodesicLine.plain g lat1 lon1 azi1) s (g.direct lat1 lon1 azi1 s).1 := by
  have hcaps := (x3_l_start g lat1 lon1 azi1).1
  have flat := (x3_l_start g lat1 lon1 azi1).2.1
  rw [x3_l_direct]
  obtain ⟨L, hL⟩ : ∃ L, L = GeodesicLine.plain g lat1 lon1 azi1 := ⟨_, rfl⟩
  rw [← hL] at hcaps flat ⊢
  rw [← flat] at hf
  obtain ⟨om, n1, n2, y1, y2, n3, n4⟩ := x3_l_only 392 384 (Or.inr ⟨rfl, rfl⟩)
  have arc : ¬ Rs.bitAnd 0 (GEOD_ARCMODE (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 1 ≠ 0; decide
  have din : Rs.bitAnd 35723 (Rs.bitAnd (GEOD_DISTANCE_IN (α := ℝ)) (OUT_ALL (α := ℝ))) ≠ 0 := by
    show Rs.bitAnd 35723 (Rs.bitAnd (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) 32640) ≠ 0
    decide
  have az : Rs.bitAnd 384 (GEOD_AZIMUTH (α := ℝ)) = 0 := by show Rs.bitAnd 384 (Rs.shl 1 9) = 0; decide
  have arcF : ¬ (false = true) := by simp
  have nu : ¬ Rs.bitAnd 0 (GEOD_LONG_UNROLL (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 (Rs.shl 1 15) ≠ 0; decide
  unfold AtPole
  intro t sig ssig2 csig2 hne
  show (L.genposition 0 s 392).lat2 = _
  obtain ⟨p, hp⟩ : ∃ p, p = L.genposition 0 s 392 := ⟨_, rfl⟩
  rw [← hp]
  simp only [csig2, ssig2, sig, t] at hne ⊢
  clear csig2 ssig2 sig t
  unfold GeodesicLine.genposition at hp
  simp -zeta -zetaHave only [id_run, id_pure, hcaps, om, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
    or_false, false_or, ite_false, ite_true, arcF, n1, n2, y1, y2, n3, n4, nu, num_abs, num_gt, hf, Bool.false_eq_true, ne_eq, az] at hp
  simp only [id_run, id_pure, hcaps, om, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
    or_false, false_or, ite_false, ite_true, arcF, n1, n2, y1, y2, n3, n4, nu, num_abs, num_gt, hf, num_add, num_mul,
    num_div, num_sub, num_neg, num_sin, num_cos, num_sqrt, num_hypot, num_eq, zero_lit, Bool.false_eq_true, ne_eq, hne, az] at hp
  rw [hp]

set_option maxHeartbeats 1000000 in
/-- What `direct` computes along a meridian, and its latitude if it ends exactly at a pole. -/
theorem z6_direct_meridian (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 s t1 : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hz : sin (azi1 * (π / 180)) = 0) (h2 : sinReduced (1 - f) lat1 = sin t1)
    (h3 : cosReduced (1 - f) lat1 * cos (azi1 * (π / 180)) = cos t1) :
    let e := third (1 ^ 2 * (f * (2 - f) / (1 - f) ^ 2))
    let τ := t1 + series (C1 e) t1 + s / A1 e
    let u := τ + series (C1p e) τ
    (cos u = 0 → (g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 = atan2dx (sin u) ((1 - f) * tiny)) ∧
      (cos u ≠ 0 → (g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 = atan2dx (sin u) ((1 - f) * |cos u|) ∧
      ∃ k : ℤ, (g.direct lat1 lon1 azi1 (a * (1 - f) * s)).2 * (π / 180) = lon1 * (π / 180) + (if 0 < cos u * cos t1 then 0 else π) + 2 * π * k) := by
  intro e τ u
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have n1 := z6_third_small hf
  have N : Arc (1 - f) (f * (2 - f) / (1 - f) ^ 2) 0 1 := ⟨g0, by field_simp; ring, by norm_num⟩
  have h : ¬ (0.01 : ℝ) < |g.f| := by rw [hg.flat]; norm_num at hf ⊢; exact hf
  have hr := And.intro (z6_direct_at_pole g lat1 lon1 azi1 (a * (1 - f) * s) h) (x3_l_directly g lat1 lon1 azi1 (a * (1 - f) * s) h)
  obtain ⟨L, hL⟩ : ∃ L, L = GeodesicLine.plain g lat1 lon1 azi1 := ⟨_, rfl⟩
  obtain ⟨caps, lf, lf1, lb, llon⟩ := x3_l_start g lat1 lon1 azi1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := x3_l_known g lat1 lon1 azi1 hl (by rw [hg.axes]; exact hc)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := x3_l_b12 g lat1 lon1 azi1
  have m0 := x3_l_b11 g lat1 lon1 azi1
  simp only [← hL] at caps lf lf1 lb llon k1 k2 k3 k4 k5 k6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9
  rw [← hL] at hr
  rw [hg.axes] at k1 k2 k3 k4 k5 k6 lf1
  rw [hg.flat] at lf
  rw [hg.polar] at lb
  obtain ⟨al, hal⟩ : ∃ al, al = azi1 * (π / 180) := ⟨_, rfl⟩
  simp only [← hal] at hz h3 k1 k2 k3 k4 k5 k6
  have a1 := sin_sq_add_cos_sq al
  have cal2 : cos al ^ 2 = 1 := by rw [hz] at a1; linarith
  have cal : cos al ≠ 0 := by intro z; rw [z] at cal2; norm_num at cal2
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have c0 : 0 < cosReduced (1 - f) lat1 := lt_of_lt_of_le t0 hc
  have ct : cos t1 ≠ 0 := by rw [← h3]; exact mul_ne_zero c0.ne' cal
  rw [ite_eq_left (Or.inr cal), h2, h3] at k3 k4
  rw [ite_eq_left (Or.inr cal), h3] at k6
  have nn : norm2 (sin t1) (cos t1) = (sin t1, cos t1) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, sin_sq_add_cos_sq, sqrt_one, div_one]
  rw [nn] at k3 k4
  rw [hz, zero_mul] at k1
  rw [hz, zero_mul, cal2] at k2
  have hca : L.calp0 = 1 := by rw [k2]; norm_num
  rw [hca] at m0
  rw [k1] at k5 m8
  rw [zero_mul] at k5
  have hk : L.k2 = 1 ^ 2 * (f * (2 - f) / (1 - f) ^ 2) := by rw [m0, x3_r_geod_sq', hg.second]
  obtain ⟨kk, small⟩ := x3_t_third hf N
  have th : L.k2 / (2.0 * (1.0 + Num.sqrt (1.0 + L.k2)) + L.k2) = e := by
    simp only [e, third]; rw [num_sqrt, one_lit, show (2.0 : ℝ) = 2 by norm_num, hk]
  rw [th] at m1 m2 m3 m7 m8
  change |e| ≤ _ at small
  obtain ⟨e0, e1⟩ := abs_le.mp (small.trans n1)
  obtain ⟨q1, q2, q3⟩ := (x3_r_c1f e).resolve_right (by linarith)
  have b11 : L.b11 = series (C1 e) t1 := by rw [m4, k3, k4, m2, q1]; exact x3_r_series t1 (C1 e) 0
  have a3c : L.a3c = 0 := by rw [m8]; simp
  have tau1 : L.stau1 = sin (t1 + L.b11) ∧ L.ctau1 = cos (t1 + L.b11) := by
    rw [m5, m6, sin_add, cos_add, k3, k4]
    exact ⟨rfl, rfl⟩
  have A0 : 0 < A1 e := by linarith [(x3_j_size small n1 t1).2.2.1]
  have pos := hr
  simp only [AtPole, AtDistance, lonOut] at pos
  have ht : a * (1 - f) * s / (L.b * (1.0 + L.a1m1)) = s / A1 e := by
    rw [lb, one_lit, m1, q3]
    field_simp
  rw [ht, tau1.1, tau1.2, ← sin_add, ← cos_add, m3, q2, x3_r_series _ (C1p e) 0, k3, k4, k1, hca] at pos
  obtain ⟨sig, hsig⟩ : ∃ sig, sig = s / A1 e - (-series (C1p e) (t1 + L.b11 + s / A1 e) - L.b11) := ⟨_, rfl⟩
  rw [← hsig, ← sin_add, ← cos_add] at pos
  have hu : t1 + sig = u := by simp only [u, τ]; rw [hsig, b11]; ring
  rw [hu] at pos
  have root : √((0 : ℝ) ^ 2 + (1 * cos u) ^ 2) = |cos u| := by rw [one_mul, zero_pow two_ne_zero, zero_add, sqrt_sq_eq_abs]
  rw [root] at pos
  refine ⟨fun cu => ?_, fun cu => ?_⟩
  · have := pos.1 (abs_eq_zero.mpr cu)
    rw [lf1, one_mul] at this
    exact this
  replace pos := pos.2 (abs_ne_zero.mpr cu)
  rw [lf1, llon, one_mul, a3c, k5, k6] at pos
  simp only [Prod.mk.injEq] at pos
  refine ⟨pos.1, ?_⟩
  have pos2 := pos.2.1
  simp only [zero_mul, mul_zero, sub_zero, add_zero] at pos2
  have hw : Num.atan2 (0 : ℝ) (cos u * cos t1) = if 0 < cos u * cos t1 then 0 else π := by
    rw [num_atan2, show (⟨cos u * cos t1, 0⟩ : ℂ) = ((cos u * cos t1 : ℝ) : ℂ) from rfl]
    split_ifs with q
    · exact Complex.arg_ofReal_of_nonneg q.le
    · exact Complex.arg_ofReal_of_neg (lt_of_le_of_ne (not_lt.mp q) (mul_ne_zero cu ct))
  rw [hw] at pos2
  obtain ⟨w, hww⟩ : ∃ w, w = if 0 < cos u * cos t1 then 0 else π := ⟨_, rfl⟩
  rw [← hww] at pos2 ⊢
  obtain ⟨-, j1, y1⟩ := x3_d_ang_normalize_spec (ang_normalize lon1 + ang_normalize (w / DEGREE))
  obtain ⟨-, j2, y2⟩ := x3_d_ang_normalize_spec lon1
  obtain ⟨-, j3, y3⟩ := x3_d_ang_normalize_spec (w / DEGREE)
  have deg : (DEGREE : ℝ) = π / 180 := by simp only [DEGREE, HD, num_pi, num_div]; norm_num
  refine ⟨-(j1 + j2 + j3), ?_⟩
  rw [pos2, y1, y2, y3, deg]
  push_cast
  field_simp
  ring

end ProjModel.Z6Geod
