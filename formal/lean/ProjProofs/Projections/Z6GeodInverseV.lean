import ProjProofs.Projections.Z6GeodInverseU

/-! # `geodesic`: `inverse`, then `direct`, wherever the places are -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_reduced_sin {f lat : ℝ} (hf : |f| ≤ 1 / 100) (c : 0 < cosReduced (1 - f) lat) :
    |sin (lat * (π / 180))| ≤ 10203 / 10000 * |sinReduced (1 - f) lat| := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = sin (lat * (π / 180)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = cos (lat * (π / 180)) := ⟨_, rfl⟩
  have o : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact sin_sq_add_cos_sq _
  unfold cosReduced at c
  unfold sinReduced
  rw [← hS, ← hC] at c ⊢
  have D : 0 < √(C ^ 2 + ((1 - f) * S) ^ 2) := by
    refine lt_of_le_of_ne (sqrt_nonneg _) fun h => ?_
    rw [← h, div_zero] at c; exact lt_irrefl _ c
  have D1 : √(C ^ 2 + ((1 - f) * S) ^ 2) ≤ 101 / 100 := by
    refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have h1 : (1 - f) ^ 2 ≤ (101 / 100) ^ 2 := by gcongr; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg S)
    rw [mul_pow]
    norm_num at h2 ⊢
    linarith [sq_nonneg C, sq_nonneg S]
  rw [abs_div, abs_of_pos D, abs_mul, abs_of_pos g0, ← mul_div_assoc, le_div_iff₀ D]
  have h1 := mul_le_mul_of_nonneg_left D1 (abs_nonneg S)
  have h2 := mul_le_mul_of_nonneg_right (show 99 / 100 ≤ 1 - f by linarith) (abs_nonneg S)
  norm_num at h1
  linarith [abs_nonneg S]

/-- **What the solver misses, even when it gives up.** For two places off the poles and off one meridian, not both on the equator, when the solver
does not take the line for a short one: the last residual is under `7.5e-8 / √S` rad, where `S`, `1.1e-12` or more, is the larger of the sines of
the two latitudes. -/
theorem z6_missed_near (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 lat2 lon2 d : ℝ)
    (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2)
    (hne : ¬ (lat1 = 0 ∧ lat2 = 0)) (hd : (ang_diff lon1 lon2).1 = d) (d0 : d ≠ 0) (d1 : |d| < 180) (long : ¬ ShortLine g lat1 lat2 d)
    (S : ℝ) (hS : S = max |sin (lat1 * (π / 180))| |sin (lat2 * (π / 180))|) (S1 : 1.1e-12 ≤ S) :
    |missed g lat1 lon1 lat2 lon2| ≤ 7.5e-8 / √S := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have dg : (0 : ℝ) < π / 180 := by positivity
  have t0 := z6_tiny.1
  obtain ⟨-, -, -, miss⟩ := z6_solution_link g a f hg ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 (fun h => absurd h hne) hd d0 d1 long
  rw [miss]
  obtain ⟨S1', C1, S2, C2, sF, p1, p2, u1, u2, le, -⟩ := z6_frame g a f hg hf lat1 lat2 h1 h2 c1 c2
  obtain ⟨σs, -, -⟩ := z6_south_sign lat1 lat2
  have σa : |south lat1 lat2| = 1 := by rcases σs with h | h <;> rw [h] <;> norm_num
  have cF : 0 < cosReduced (1 - f) (far lat1 lat2) := by rw [← C1]; exact p1
  have cN : 0 < cosReduced (1 - f) (near lat1 lat2) := by rw [← C2]; exact p2
  have big : S ≤ 10203 / 10000 * -farS g lat1 lat2 := by
    have e1 : |sin (far lat1 lat2 * (π / 180))| ≤ 10203 / 10000 * -farS g lat1 lat2 := by
      rw [← abs_of_nonpos sF, S1', abs_mul, σa, one_mul]; exact z6_reduced_sin hf cF
    have e2 : |sin (near lat1 lat2 * (π / 180))| ≤ 10203 / 10000 * -farS g lat1 lat2 := by
      have h := z6_reduced_sin hf cN
      rw [S2, abs_mul, σa, one_mul] at le
      exact h.trans (mul_le_mul_of_nonneg_left le (by norm_num))
    rw [hS]
    unfold far at e1
    unfold near at e2
    split_ifs at e1 e2
    · exact max_le e2 e1
    · exact max_le e1 e2
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) S1
  have l1 : |d| * (π / 180) < π := by nlinarith only [d1, dg, pi_pos]
  have east := z6_start_east g (farS g lat1 lat2) (farC g lat1 lat2) √(1 + g.ep2 * (farS g lat1 lat2 * farS g lat1 lat2)) (nearS g lat1 lat2)
    (nearC g lat1 lat2) √(1 + g.ep2 * (nearS g lat1 lat2 * nearS g lat1 lat2)) (|d| * (π / 180)) (sin (|d| * (π / 180))) (cos (|d| * (π / 180)))
    (c := #[0, 0, 0, 0, 0, 0, 0]) rfl
  change (begun g lat1 lat2 d).2.size = 7 ∧ 0 < (begun g lat1 lat2 d).1.salp1 ∧ (begun g lat1 lat2 d).1.salp1 ^ 2 +
      (begun g lat1 lat2 d).1.calp1 ^ 2 = 1 at east
  have key := z6_gave_up g a f hg hf (farS g lat1 lat2) (farC g lat1 lat2) (nearS g lat1 lat2) (nearC g lat1 lat2)
    √(1 + g.ep2 * (farS g lat1 lat2 * farS g lat1 lat2)) √(1 + g.ep2 * (nearS g lat1 lat2 * nearS g lat1 lat2)) _ _ (|d| * (π / 180)) _ east.1
    (by norm_num at S1 ⊢; linarith) p1 p2 u1 u2 le (by positivity) l1 east.2.1 east.2.2
  refine key.trans ?_
  have fs0 : 0 < -farS g lat1 lat2 := by linarith
  rw [div_le_div_iff₀ (sqrt_pos.mpr fs0) (sqrt_pos.mpr S0)]
  have r1 : √S ≤ 1.0101 * √(-farS g lat1 lat2) := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt fs0.le]; norm_num; linarith
  have := mul_le_mul_of_nonneg_left r1 (show (0 : ℝ) ≤ 7.4e-8 by norm_num)
  refine this.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)

theorem z6_whole_turn (x : ℝ) : ∃ k : ℤ, |(x - 360 * k) * (π / 180)| ≤ π := by
  refine ⟨round (x / 360), ?_⟩
  have r := abs_sub_round (x / 360)
  rw [show (x - 360 * (round (x / 360) : ℝ)) * (π / 180) = (x / 360 - round (x / 360)) * (2 * π) by ring, abs_mul,
    abs_of_pos (show 0 < 2 * π by positivity)]
  have := mul_le_mul_of_nonneg_right r (show 0 ≤ 2 * π by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- **`inverse`, then `direct`**, whatever case the solver takes. Two places off the poles, whose longitudes differ by `d` degrees. If `|d| = 180`,
the ellipsoid is oblate, or the sum of the tangents of the latitudes is 1/4 or more; if the solver takes the line for a short one, `|d|` is not
between `180 (1 - 1e-16)` and 180. With `(s, az)` the answer of `inverse`, `direct` from the first place answers the second latitude within `795
|n|^7 + 4e-14 |f| + 1e-89` rad (395 in the place of 795 off the poles by more than the limit below), and the second longitude, by whole turns, so
that the gap times the cosine of the latitude is at most `r cos + 101000 |n|^7 + 1.3e-11 |f| + 4e-87` rad; off the poles by more than `32000 |n|^7 +
4e-12 |f| + 1e-87`, the gap itself is at most `r + (254 |n|^7 + 1e-13 |f| + 1e-90) / cos`. Here `r` is at most `8 * 2^-52`, that is `1.8e-15`,
unless the solver gave up on its residual; then `r` is the residual, and it is at most `7.5e-8 / √S` when `S`, the larger of the
sines of the latitudes, is at least `1.1e-12`. -/
theorem z6_inverse_then_direct (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (gga : g.a = a) (gn : g.n = f / (2 - f)) (et : g.etol2 ≤ 7e-8)
    (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 lat2 lon2 d : ℝ) (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1)
    (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2) (hd : (ang_diff lon1 lon2).1 = d)
    (anti : |d| = 180 → 0 ≤ f ∨ 1 / 4 ≤ |tan (lat1 * (π / 180)) + tan (lat2 * (π / 180))|)
    (short : ShortLine g lat1 lat2 d → |d| ≤ 180 * (1 - 1e-16) ∨ |d| = 180)
    (s az la lo : ℝ) (there : g.inverse lat1 lon1 lat2 lon2 = (s, az)) (again : g.direct lat1 lon1 az s = (la, lo)) :
    0 ≤ s ∧ |(la - lat2) * (π / 180)| ≤ 795 * |f / (2 - f)| ^ 7 + 4e-14 * |f| + 1e-89 ∧
      (32000 * |f / (2 - f)| ^ 7 + 4e-12 * |f| + 1e-87 ≤ cos (lat2 * (π / 180)) →
        |(la - lat2) * (π / 180)| ≤ 395 * |f / (2 - f)| ^ 7 + 4e-14 * |f| + 1e-89) ∧
      ∃ (r : ℝ) (k : ℤ), 0 ≤ r ∧ (r ≤ 8 * 2 ^ (-52 : ℤ) ∨ GaveUp g lat1 lat2 d ∧ r = |missed g lat1 lon1 lat2 lon2|) ∧
        (∀ S, S = max |sin (lat1 * (π / 180))| |sin (lat2 * (π / 180))| → 1.1e-12 ≤ S → r ≤ 7.5e-8 / √S) ∧
        (32000 * |f / (2 - f)| ^ 7 + 4e-12 * |f| + 1e-87 ≤ cos (lat2 * (π / 180)) →
          |(lo - lon2 - 360 * k) * (π / 180)| ≤ r + (254 * |f / (2 - f)| ^ 7 + 1e-13 * |f| + 1e-90) / cos (lat2 * (π / 180))) ∧
        |(lo - lon2 - 360 * k) * (π / 180)| * cos (lat2 * (π / 180)) ≤
          r * cos (lat2 * (π / 180)) + (101000 * |f / (2 - f)| ^ 7 + 1.3e-11 * |f| + 4e-87) := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have t0 := z6_tiny.1
  have cp := z6_cos_pos c2
  have n7 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  have fa := abs_nonneg f
  obtain ⟨N, hN⟩ : ∃ N, N = |f / (2 - f)| ^ 7 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = cos (lat2 * (π / 180)) := ⟨_, rfl⟩
  have N1 : N ≤ (1 / 100) ^ 7 := by
    rw [hN]; gcongr
    rw [abs_div, abs_of_pos (show 0 < 2 - f by linarith), div_le_iff₀ (by linarith)]; linarith
  rw [← hN] at n7 ⊢
  rw [← hC] at cp ⊢
  have r0 : (0 : ℝ) ≤ 8 * 2 ^ (-52 : ℤ) := by positivity
  have r8 (S : ℝ) (hS : S = max |sin (lat1 * (π / 180))| |sin (lat2 * (π / 180))|) (S1 : 1.1e-12 ≤ S) : 8 * 2 ^ (-52 : ℤ) ≤ 7.5e-8 / √S := by
    have S0 : 0 < S := lt_of_lt_of_le (by norm_num) S1
    have : S ≤ 1 := by rw [hS]; exact max_le (abs_sin_le_one _) (abs_sin_le_one _)
    rw [le_div_iff₀ (sqrt_pos.mpr S0)]
    exact (mul_le_of_le_one_right r0 (sqrt_le_one.mpr this)).trans (by norm_num)
  have wrap (r : ℝ) (hr : 0 ≤ r) (h : 32000 * N + 4e-12 * |f| + 1e-87 ≤ C → ∃ k : ℤ, |(lo - lon2 - 360 * k) * (π / 180)| ≤ r +
      (254 * N + 1e-13 * |f| + 1e-90) / C) :
      ∃ k : ℤ, (32000 * N + 4e-12 * |f| + 1e-87 ≤ C → |(lo - lon2 - 360 * k) * (π / 180)| ≤ r + (254 * N + 1e-13 * |f| + 1e-90) / C) ∧
        |(lo - lon2 - 360 * k) * (π / 180)| * C ≤ r * C + (101000 * N + 1.3e-11 * |f| + 4e-87) := by
    by_cases w : 32000 * N + 4e-12 * |f| + 1e-87 ≤ C
    · obtain ⟨k, hk⟩ := h w
      refine ⟨k, fun _ => hk, (mul_le_mul_of_nonneg_right hk cp.le).trans ?_⟩
      rw [add_mul, div_mul_cancel₀ _ cp.ne']
      norm_num; linarith
    · obtain ⟨k, hk⟩ := z6_whole_turn (lo - lon2)
      refine ⟨k, fun h => absurd h w, ?_⟩
      have h1 := mul_le_mul (hk.trans pi_lt_d2.le) (not_le.mp w).le cp.le (by norm_num)
      have := mul_nonneg hr cp.le
      norm_num at h1 ⊢; linarith
  have E0 : 0 ≤ (254 * N + 1e-13 * |f| + 1e-90) / C := by positivity
  have small (h : 32000 * N + 4e-12 * |f| + 1e-87 ≤ C → ∃ k : ℤ, |(lo - lon2 - 360 * k) * (π / 180)| ≤ 8 * 2 ^ (-52 : ℤ) +
      (254 * N + 1e-13 * |f| + 1e-90) / C) :
      ∃ (r : ℝ) (k : ℤ), 0 ≤ r ∧ (r ≤ 8 * 2 ^ (-52 : ℤ) ∨ GaveUp g lat1 lat2 d ∧ r = |missed g lat1 lon1 lat2 lon2|) ∧
        (∀ S, S = max |sin (lat1 * (π / 180))| |sin (lat2 * (π / 180))| → 1.1e-12 ≤ S → r ≤ 7.5e-8 / √S) ∧
        (32000 * N + 4e-12 * |f| + 1e-87 ≤ C → |(lo - lon2 - 360 * k) * (π / 180)| ≤ r + (254 * N + 1e-13 * |f| + 1e-90) / C) ∧
        |(lo - lon2 - 360 * k) * (π / 180)| * C ≤ r * C + (101000 * N + 1.3e-11 * |f| + 4e-87) := by
    obtain ⟨k, k1, k2⟩ := wrap _ r0 h
    exact ⟨_, k, r0, Or.inl le_rfl, r8, k1, k2⟩
  have exact_lon (k : ℤ) (h : lo = lon2 + 360 * k) : ∃ k : ℤ, |(lo - lon2 - 360 * k) * (π / 180)| ≤ 8 * 2 ^ (-52 : ℤ) +
      (254 * N + 1e-13 * |f| + 1e-90) / C := by
    refine ⟨k, ?_⟩
    rw [h, show lon2 + 360 * (k : ℝ) - lon2 - 360 * k = 0 by ring, zero_mul, abs_zero]
    exact add_nonneg r0 E0
  have d180 : |d| ≤ 180 := by rw [← hd]; exact (ang_diff_spec lon1 lon2).1
  by_cases mer : d = 0 ∨ |d| = 180
  · obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, d = 0 ∧ κ = 1 ∨ |d| = 180 ∧ κ = -1 := by
      rcases mer with h | h
      · exact ⟨1, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨-1, Or.inr ⟨h, rfl⟩⟩
    have an : κ = -1 → 0 ≤ f ∨ 1 / 4 ≤ |tan (lat1 * (π / 180)) + tan (lat2 * (π / 180))| := by
      rcases hκ with ⟨-, k⟩ | ⟨h, -⟩
      · intro q; rw [k] at q; norm_num at q
      · exact fun _ => anti h
    obtain ⟨b0, b1, b2⟩ := z6_meridian_there_and_back g a f hg gn ha hf lat1 lon1 lat2 lon2 d κ h1 h2 c1 c2 hd hκ an s az la lo there again
    rw [← hN] at b1 b2
    rw [← hC] at b2
    refine ⟨b0, b1.trans (by linarith), fun w => (b2 (le_trans (by norm_num; linarith) w)).1.trans (by norm_num; linarith), small fun w => ?_⟩
    obtain ⟨-, k, hk⟩ := b2 (le_trans (by norm_num; linarith) w)
    exact exact_lon k hk
  rw [not_or] at mer
  obtain ⟨d0, d1'⟩ := mer
  have d1 := lt_of_le_of_ne d180 d1'
  by_cases hq : lat1 = 0 ∧ lat2 = 0
  · obtain ⟨z1, z2⟩ := hq
    subst z1; subst z2
    by_cases df : f ≤ 0 ∨ f * 180 ≤ 180 - |d|
    · obtain ⟨b1, b2, k, b3⟩ := z6_equator_there_and_back g a f hg gga ha hf lon1 lon2 d hd d0 d1 df s az la lo there again
      have z : |(la - 0) * (π / 180)| = 0 := by rw [b2, sub_self, zero_mul, abs_zero]
      rw [z]
      exact ⟨by rw [b1]; positivity, by positivity, fun _ => by positivity, small fun _ => exact_lon k b3⟩
    · rw [not_or, not_le, not_le] at df
      obtain ⟨b0, b1, k, b2⟩ := z6_equator_beyond g a f hg gn ha df.1 hf lon1 lon2 d hd d1 df.2 s az la lo there again
      rw [← hN] at b1 b2
      rw [← sub_zero la] at b1
      refine ⟨b0, b1.trans (by norm_num; linarith), fun _ => b1.trans (by norm_num; linarith), small fun _ => ⟨k, b2.trans ?_⟩⟩
      rw [hC, zero_mul, cos_zero, div_one]; norm_num; linarith
  by_cases sh : ShortLine g lat1 lat2 d
  · obtain ⟨s0, b1, b2⟩ := z6_short_there_and_back g a f hg et ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 hq hd d0
        ((short sh).resolve_right d1') sh s az la lo
      there again
    rw [← hN] at b1 b2
    rw [← hC] at b2
    refine ⟨s0, b1.trans (by norm_num; linarith), fun _ => b1.trans (by norm_num; linarith), small fun w => ?_⟩
    obtain ⟨k, b3⟩ := b2 (le_trans (by norm_num; linarith) w)
    refine ⟨k, b3.trans (le_trans (div_le_div_of_nonneg_right ?_ cp.le) (le_add_of_nonneg_left r0))⟩
    norm_num
  · have hne : lat1 = 0 ∧ lat2 = 0 → ¬ (f ≤ 0 ∨ f * 180 ≤ 180 - |d|) ∧ (solved g lat1 lat2 d).calp1 ≠ 0 := fun h => absurd h hq
    obtain ⟨b1, b2, out⟩ := z6_geodesic_there_and_back g a f hg ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 hne hd d0 d1 sh s az la lo there again
    have s0 : 0 ≤ s := by
      have h := (z6_solution_link g a f hg ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 hne hd d0 d1 sh).2.1
      have e : g.inverse lat1 lon1 lat2 lon2 = ((g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))).s12, _) := rfl
      rw [there, Prod.mk.injEq] at e
      rw [e.1]; exact h
    rw [← hN] at b1 b2
    rw [← hC] at b2
    refine ⟨s0, b1.trans (by norm_num; linarith), fun _ => b1.trans (by norm_num; linarith), ?_⟩
    have tail : 250 * N / C ≤ (254 * N + 1e-13 * |f| + 1e-90) / C := div_le_div_of_nonneg_right (by norm_num; linarith) cp.le
    obtain ⟨k, k1, k2⟩ := wrap |missed g lat1 lon1 lat2 lon2| (abs_nonneg _) fun w => by
      obtain ⟨k, b3⟩ := b2 (le_trans (by norm_num; linarith) w)
      exact ⟨k, b3.trans (add_le_add le_rfl tail)⟩
    exact ⟨_, k, abs_nonneg _, out.imp LT.lt.le fun o => ⟨o, rfl⟩,
      fun S hS S1 => z6_missed_near g a f hg ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 hq hd d0 d1 sh S hS S1, k1, k2⟩

end ProjModel.Z6Geod
