import ProjProofs.Projections.Z6GeodInverseM

/-! # `geodesic`: `direct` undoes `inverse`, the cases together -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_cos_pos {f lat : ℝ} (c : (tiny : ℝ) ≤ cosReduced (1 - f) lat) : 0 < cos (lat * (π / 180)) := by
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have := lt_of_lt_of_le t0 c
  unfold cosReduced at this
  by_contra z
  exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp z) (sqrt_nonneg _)))

set_option maxHeartbeats 800000 in
/-- The longitude that `direct` answers is from -180 to 180 degrees, for a flattening of `1/100` or less. -/
theorem z6_direct_range (g : Geodesic ℝ) (lat1 lon1 azi1 s : ℝ) (hf : ¬ (0.01 : ℝ) < |g.f|) : |(g.direct lat1 lon1 azi1 s).2| ≤ 180 := by
  have hcaps := (x3_l_start g lat1 lon1 azi1).1
  have flat := (x3_l_start g lat1 lon1 azi1).2.1
  rw [x3_l_direct]
  obtain ⟨L, hL⟩ : ∃ L, L = GeodesicLine.plain g lat1 lon1 azi1 := ⟨_, rfl⟩
  rw [← hL] at hcaps flat ⊢
  rw [← flat] at hf
  obtain ⟨t, ht⟩ : ∃ t, t = s / (L.b * (1.0 + L.a1m1)) := ⟨_, rfl⟩
  obtain ⟨sig, hsig⟩ : ∃ sig, sig = t - (-(sin_series (L.stau1 * cos t + L.ctau1 * sin t) (L.ctau1 * cos t - L.stau1 * sin t) L.c1pa
      (N_SERIES (α := ℝ))) - L.b11) := ⟨_, rfl⟩
  by_cases hne : √(L.salp0 ^ 2 + (L.calp0 * (L.csig1 * cos sig - L.ssig1 * sin sig)) ^ 2) ≠ 0
  · have pl := (x3_l_place L hcaps s hf 392 384 (x3_l_only _ _ (Or.inr ⟨rfl, rfl⟩)) (by simp only [← ht, ← hsig]; exact hne)).2.1
    rw [pl]
    exact (x3_d_ang_normalize_spec _).1
  rw [hsig, ht] at hne
  clear hsig ht sig t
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
  obtain ⟨p, hp⟩ : ∃ p, p = L.genposition 0 s 392 := ⟨_, rfl⟩
  rw [← hp]
  unfold GeodesicLine.genposition at hp
  simp -zeta -zetaHave only [id_run, id_pure, hcaps, om, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
    or_false, false_or, ite_false, ite_true, arcF, n1, n2, y1, y2, n3, n4, nu, num_abs, num_gt, hf, Bool.false_eq_true, ne_eq, az] at hp
  rw [not_not] at hne
  simp only [id_run, id_pure, hcaps, om, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
    or_false, false_or, ite_false, ite_true, arcF, n1, n2, y1, y2, n3, n4, nu, num_abs, num_gt, hf, num_add, num_mul,
    num_div, num_sub, num_neg, num_sin, num_cos, num_sqrt, num_hypot, num_eq, zero_lit, Bool.false_eq_true, ne_eq, hne, az] at hp
  rw [hp]
  exact (x3_d_ang_normalize_spec _).1

/-- **There and back along a meridian**: two places off the poles, on the same meridian (`d = 0`), or on opposite meridians (`|d| = 180`); then, on
a prolate ellipsoid, the sum of the tangents of their latitudes must be 1/4 or more. With `(s, az)` the answer of `inverse`, `direct` from the first
place answers the second latitude within `795 |n|^7 + 1e-89` rad; when its cosine is `25000 |n|^7 + 1e-87` or more, within `395 |n|^7 + 2e-90` rad,
and its longitude exactly, by whole turns. -/
theorem z6_meridian_there_and_back (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (gn : g.n = f / (2 - f)) (ha : 0 < a) (hf : |f| ≤ 1 / 100)
    (lat1 lon1 lat2 lon2 d κ : ℝ) (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1)
    (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2) (hd : (ang_diff lon1 lon2).1 = d)
    (hκ : d = 0 ∧ κ = 1 ∨ |d| = 180 ∧ κ = -1) (anti : κ = -1 → 0 ≤ f ∨ 1 / 4 ≤ |tan (lat1 * (π / 180)) + tan (lat2 * (π / 180))|)
    (s az la lo : ℝ) (there : g.inverse lat1 lon1 lat2 lon2 = (s, az)) (again : g.direct lat1 lon1 az s = (la, lo)) :
    0 ≤ s ∧ |(la - lat2) * (π / 180)| ≤ 795 * |f / (2 - f)| ^ 7 + 1e-89 ∧
      (25000 * |f / (2 - f)| ^ 7 + 1e-87 ≤ cos (lat2 * (π / 180)) →
        |(la - lat2) * (π / 180)| ≤ 395 * |f / (2 - f)| ^ 7 + 2e-90 ∧ ∃ k : ℤ, lo = lon2 + 360 * k) := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  obtain ⟨s0, m1, m2, mer⟩ := z6_meridian_arc g a f hg gn ha hf lat1 lon1 lat2 lon2 d κ h1 h2 c1 c2 hd hκ anti
  obtain ⟨sol, hsol⟩ : ∃ sol, sol = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := ⟨_, rfl⟩
  have e : g.inverse lat1 lon1 lat2 lon2 = (sol.s12, atan2dx sol.salp1 sol.calp1) := by rw [hsol]; rfl
  rw [← hsol] at s0 m1 m2 mer
  rw [there, Prod.mk.injEq] at e
  obtain ⟨y1, y2⟩ := z6_azimuth (x := sol.salp1) (y := sol.calp1) (by rw [m1]; rcases m2 with h | h <;> rw [h] <;> norm_num)
  rw [← e.2] at y1 y2
  rw [← e.1] at s0 mer
  have hκ' : κ = 1 ∨ κ = -1 := by rcases hκ with ⟨-, k⟩ | ⟨-, k⟩ <;> simp [k]
  have b0 := z6_meridian_direct_lat g a f hg ha hf lat1 lon1 az lat2 sol.calp1 κ _ _ h1 c1 h2 (lt_of_lt_of_le t0 c2) (by rw [y1, m1]) y2 m2 hκ' mer
    (by norm_num)
  rw [mul_div_cancel₀ _ (mul_pos ha g0).ne', again] at b0
  refine ⟨s0, b0.trans (by norm_num; linarith), fun wide => ?_⟩
  obtain ⟨b1, k, b2⟩ := z6_meridian_direct g a f hg ha hf lat1 lon1 az lat2 sol.calp1 κ _ _ h1 c1 h2 (lt_of_lt_of_le t0 c2)
      (by rw [y1, m1]) y2 m2 hκ' mer
    (le_trans (by norm_num) wide)
  rw [mul_div_cancel₀ _ (mul_pos ha g0).ne', again] at b1 b2
  obtain ⟨-, ⟨j, hj⟩, -⟩ := ang_diff_spec lon1 lon2
  rw [hd] at hj
  have p : π / 180 ≠ 0 := by positivity
  have turn : ∃ i : ℤ, (if κ = 1 then 0 else π) = (d + 360 * i) * (π / 180) := by
    rcases hκ with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨0, by rw [if_pos h', h]; simp⟩
    · rw [if_neg (by rw [h']; norm_num)]
      rcases abs_choice d with w | w
      · exact ⟨0, by rw [← w, h]; push_cast; ring⟩
      · exact ⟨1, by rw [show d = -180 by linarith]; push_cast; ring⟩
  obtain ⟨i, hi⟩ := turn
  rw [hi] at b2
  refine ⟨b1.trans (by norm_num), k + i - j, mul_right_cancel₀ p ?_⟩
  rw [b2]
  push_cast
  linear_combination (π / 180) * hj


set_option maxHeartbeats 1000000 in
/-- **`direct` undoes `inverse`**, whatever case the solver takes. Two places off the poles whose longitudes differ by `d` degrees, `|d| < 180`; if
both are on the equator, `d ≠ 0` and, on an oblate ellipsoid, `|d| ≤ 180 (1 - f)`; if the solver takes the line for a short one, `|d| ≤ 178`. With
`(s, az)` the answer of `inverse`, `direct` from the first place over `s`, in the azimuth `az` or, on a meridian, in an azimuth with the same cosine
but for its sign and a sine of at most `1e-16`, answers the second latitude within `520 |n|^7 + 4e-14 |f| + 2.1e-16` rad, and the second longitude,
by whole turns, within `r + (254 |n|^7 + 1e-13 |f| + 2e-16) / cos` rad. Here `r = 8 * 2^-52`, that is `1.8e-15`, unless the solver gave up on its
residual; then `r` is the residual. -/
theorem z6_direct_undoes_inverse (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (gga : g.a = a) (gn : g.n = f / (2 - f)) (et : g.etol2 ≤ 7e-8)
    (ha : 0 < a)
    (hf : |f| ≤ 1 / 100) (lat1 lon1 lat2 lon2 d : ℝ) (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1)
    (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2) (hd : (ang_diff lon1 lon2).1 = d) (d1 : |d| < 180)
    (eq : lat1 = 0 → lat2 = 0 → d ≠ 0 ∧ (f ≤ 0 ∨ f * 180 ≤ 180 - |d|)) (short : ShortLine g lat1 lat2 d → |d| ≤ 178)
    (wide : 32000 * |f / (2 - f)| ^ 7 + 4e-12 * |f| + 2.1e-14 ≤ cos (lat2 * (π / 180)))
    (s az az' la lo : ℝ) (there : g.inverse lat1 lon1 lat2 lon2 = (s, az))
    (turn : az' = az ∨ d = 0 ∧ |sin (az' * (π / 180))| ≤ 1e-16 ∧ 0 < cos (az * (π / 180)) * cos (az' * (π / 180)))
    (again : g.direct lat1 lon1 az' s = (la, lo)) :
    0 ≤ s ∧ |(la - lat2) * (π / 180)| ≤ 520 * |f / (2 - f)| ^ 7 + 4e-14 * |f| + 2.1e-16 ∧
      ∃ (r : ℝ) (k : ℤ), (r = 8 * 2 ^ (-52 : ℤ) ∨ GaveUp g lat1 lat2 d ∧ r = |missed g lat1 lon1 lat2 lon2|) ∧
        |(lo - lon2 - 360 * k) * (π / 180)| ≤ r + (254 * |f / (2 - f)| ^ 7 + 1e-13 * |f| + 2e-16) / cos (lat2 * (π / 180)) := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have cp := z6_cos_pos c2
  have n7 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  have fa := abs_nonneg f
  have r0 : (0 : ℝ) ≤ 8 * 2 ^ (-52 : ℤ) := by positivity
  have E0 : 0 ≤ (254 * |f / (2 - f)| ^ 7 + 1e-13 * |f| + 2e-16) / cos (lat2 * (π / 180)) := by positivity
  have exact_lon (k : ℤ) (h : lo = lon2 + 360 * k) : ∃ (r : ℝ) (k : ℤ),
      (r = 8 * 2 ^ (-52 : ℤ) ∨ GaveUp g lat1 lat2 d ∧ r = |missed g lat1 lon1 lat2 lon2|) ∧
      |(lo - lon2 - 360 * k) * (π / 180)| ≤ r + (254 * |f / (2 - f)| ^ 7 + 1e-13 * |f| + 2e-16) / cos (lat2 * (π / 180)) := by
    refine ⟨_, k, Or.inl rfl, ?_⟩
    rw [h, show lon2 + 360 * (k : ℝ) - lon2 - 360 * k = 0 by ring, zero_mul, abs_zero]
    exact add_nonneg r0 E0
  by_cases hq : lat1 = 0 ∧ lat2 = 0
  · obtain ⟨d0, df⟩ := eq hq.1 hq.2
    rw [turn.resolve_right (fun h => d0 h.1)] at again
    obtain ⟨z1, z2⟩ := hq
    subst z1; subst z2
    obtain ⟨b1, b2, k, b3⟩ := z6_equator_there_and_back g a f hg gga ha hf lon1 lon2 d hd d0 d1 df s az la lo there again
    refine ⟨by rw [b1]; positivity, ?_, exact_lon k b3⟩
    rw [b2, sub_self, zero_mul, abs_zero]; positivity
  by_cases d0 : d = 0
  · have flat : ¬ (1 : ℝ) = -1 := by norm_num
    obtain ⟨s0, m1, m2, mer⟩ := z6_meridian_arc g a f hg gn ha hf lat1 lon1 lat2 lon2 d 1 h1 h2 c1 c2 hd (Or.inl ⟨d0, rfl⟩)
        (fun h => absurd h flat)
    obtain ⟨sol, hsol⟩ : ∃ sol, sol = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := ⟨_, rfl⟩
    have e : g.inverse lat1 lon1 lat2 lon2 = (sol.s12, atan2dx sol.salp1 sol.calp1) := by rw [hsol]; rfl
    rw [← hsol] at s0 m1 m2 mer
    rw [there, Prod.mk.injEq] at e
    obtain ⟨y1, y2⟩ := z6_azimuth (x := sol.salp1) (y := sol.calp1) (by rw [m1]; rcases m2 with h | h <;> rw [h] <;> norm_num)
    rw [← e.2] at y1 y2
    rw [← e.1] at s0 mer
    have near : |sin (az' * (π / 180))| ≤ 1e-16 ∧ 0 < sol.calp1 * cos (az' * (π / 180)) := by
      rcases turn with h | ⟨-, h, h'⟩
      · rw [h, y1, y2, m1, abs_zero]
        exact ⟨by norm_num, by rcases m2 with h | h <;> rw [h] <;> norm_num⟩
      · rw [y2] at h'; exact ⟨h, h'⟩
    obtain ⟨-, ⟨j, hj⟩, -⟩ := ang_diff_spec lon1 lon2
    rw [hd, d0] at hj
    by_cases hz : sin (az' * (π / 180)) = 0
    · have q : cos (az' * (π / 180)) = sol.calp1 := by
        have one := sin_sq_add_cos_sq (az' * (π / 180))
        rw [hz] at one
        have : cos (az' * (π / 180)) = 1 ∨ cos (az' * (π / 180)) = -1 := mul_self_eq_one_iff.mp (by rw [← pow_two]; linarith)
        have w := near.2
        rcases m2 with h | h <;> rcases this with h' | h' <;> rw [h, h'] at w ⊢ <;> norm_num at w
      obtain ⟨b1, k, b2⟩ := z6_meridian_direct g a f hg ha hf lat1 lon1 az' lat2 sol.calp1 1 _ _ h1 c1 h2 (lt_of_lt_of_le t0 c2) hz q m2
          (Or.inl rfl) mer
        (le_trans (by norm_num; linarith) wide)
      rw [mul_div_cancel₀ _ (mul_pos ha g0).ne', again] at b1 b2
      refine ⟨s0, b1.trans (by norm_num; linarith), exact_lon (k - j) ?_⟩
      have p : π / 180 ≠ 0 := by positivity
      refine mul_right_cancel₀ p ?_
      rw [b2, if_pos rfl]
      push_cast
      linear_combination (π / 180) * hj
    · obtain ⟨b1, k, b2⟩ := z6_meridian_hair g a f hg ha hf lat1 lon1 az' lat2 sol.calp1 _ _ 1e-16 h1 c1 h2 (lt_of_lt_of_le t0 c2) hz near.1
          (by norm_num) m2
        near.2 mer (le_trans (by norm_num; linarith) wide)
      rw [mul_div_cancel₀ _ (mul_pos ha g0).ne', again] at b1 b2
      refine ⟨s0, b1.trans (by norm_num; linarith), _, k - j, Or.inl rfl, ?_⟩
      have e' : (lo - lon2 - 360 * ((k - j : ℤ) : ℝ)) * (π / 180) = lo * (π / 180) - (lon1 * (π / 180) + 2 * π * k) := by
        push_cast
        linear_combination (π / 180) * hj
      rw [e']
      refine b2.trans (le_trans (div_le_div_of_nonneg_right ?_ cp.le) (le_add_of_nonneg_left r0))
      norm_num; linarith
  rw [turn.resolve_right (fun h => d0 h.1)] at again
  by_cases sh : ShortLine g lat1 lat2 d
  · obtain ⟨s0, b1, b2⟩ := z6_short_there_and_back g a f hg et ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 hq hd d0
        ((short sh).trans (by norm_num)) sh s az la lo there again
    obtain ⟨k, b3⟩ := b2 (le_trans (by norm_num; linarith) wide)
    refine ⟨s0, b1.trans (by norm_num; linarith), _, k, Or.inl rfl, b3.trans
        (le_trans (div_le_div_of_nonneg_right ?_ cp.le) (le_add_of_nonneg_left r0))⟩
    norm_num
  · obtain ⟨b1, b2, out⟩ := z6_geodesic_there_and_back g a f hg ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2
        (fun h => absurd h hq) hd d0 d1 sh s az la lo there again
    obtain ⟨k, b3⟩ := b2 (le_trans (by norm_num; linarith) wide)
    have s0 : 0 ≤ s := by
      have h := (z6_solution_link g a f hg ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 (fun h => absurd h hq) hd d0 d1 sh).2.1
      have e : g.inverse lat1 lon1 lat2 lon2 = ((g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))).s12, _) := rfl
      rw [there, Prod.mk.injEq] at e
      rw [e.1]; exact h
    have tail : 250 * |f / (2 - f)| ^ 7 / cos (lat2 * (π / 180)) ≤ (254 * |f / (2 - f)| ^ 7 + 1e-13 * |f| + 2e-16) / cos (lat2 * (π / 180)) :=
      div_le_div_of_nonneg_right (by norm_num; linarith) cp.le
    refine ⟨s0, b1.trans (by norm_num; linarith), ?_⟩
    rcases out with o | o
    · exact ⟨_, k, Or.inl rfl, b3.trans (add_le_add o.le tail)⟩
    · exact ⟨_, k, Or.inr ⟨o, rfl⟩, b3.trans (add_le_add le_rfl tail)⟩

end ProjModel.Z6Geod
