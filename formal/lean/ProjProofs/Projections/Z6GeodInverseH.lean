import ProjProofs.Core.GeodFullEquator
import ProjProofs.Projections.Z6GeodInverseG

/-! # `geodesic`: the inverse problem, then the direct one: near places, the equator, and the whole -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_flat_third {f : ℝ} (hf : |f| ≤ 1 / 100) : |f| ≤ 201 / 100 * |f / (2 - f)| := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  rw [abs_div, abs_of_pos (show 0 < 2 - f by linarith), mul_div_assoc', le_div_iff₀ (by linarith)]
  nlinarith [abs_nonneg f]

set_option maxHeartbeats 3000000 in
/-- **The short line of `inverse_start`**, when the longitudes differ by `180 (1 - 1e-16)` degrees at most: the azimuths it answers are those of an
arc of geodesic between the two latitudes, its length is that of the arc within `3e-14 |f| + |n|^7` half-axes, and the difference of longitude is
the one asked, as near once multiplied by the cosine of the second reduced latitude. The solver takes this way only under `7e-8` rad of arc, half a
metre on the Earth. -/
theorem z6_short_link (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (et : g.etol2 ≤ 7e-8) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 lat2 lon2 d : ℝ)
    (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2)
    (hne : ¬ (lat1 = 0 ∧ lat2 = 0)) (hd : (ang_diff lon1 lon2).1 = d) (d0 : d ≠ 0) (d1 : |d| ≤ 180 * (1 - 1e-16)) (short : ShortLine g lat1 lat2 d) :
    let sol := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
    0 ≤ sol.s12 ∧ ∃ s' L', Link f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) sol.salp1 sol.calp1 (sinReduced (1 - f) lat2)
        (cosReduced (1 - f) lat2)
        sol.salp2 sol.calp2 s' L' ∧ |sol.s12 / (a * (1 - f)) - s'| ≤ 3e-14 * |f| + |f / (2 - f)| ^ 7 ∧
      |L' - d * (π / 180)| * cosReduced (1 - f) lat2 ≤ 6e-14 * |f| + |f / (2 - f)| ^ 7 := by
  intro sol
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have dg : (0 : ℝ) < π / 180 := by positivity
  have dpos := abs_pos.mpr d0
  have hs : 0 < sin (|d| * (π / 180)) := sin_pos_of_pos_of_lt_pi (mul_pos dpos dg) (by nlinarith [pi_pos])
  obtain ⟨S1, C1, S2, C2, sF, p1, p2, u1, u2, le, hp, n1, n2, m1, m2, a1, a2, neg⟩ := z6_frame g a f hg hf lat1 lat2 h1 h2 c1 c2
  have sF := neg hne
  obtain ⟨σs, -, -⟩ := z6_south_sign lat1 lat2
  obtain ⟨q1, q2, q3⟩ := z6_solution_arc g lat1 lon1 lat2 lon2 d (farS g lat1 lat2) (farC g lat1 lat2) (nearS g lat1 lat2) (nearC g lat1 lat2) _ _ _ _
    h1 h2 hd hs.ne' hp (x3_d_sincosdx_eq _) (x3_d_sincosdx_eq _) n1 n2 m1 m2 (fun q => sF.ne q.1) a1 a2 short
  change _ = (begun g lat1 lat2 d).1.sig12 * g.b * (begun g lat1 lat2 d).1.dnm at q1
  change _ → _ = (begun g lat1 lat2 d).1.salp2 * _ ∧ _ = -((begun g lat1 lat2 d).1.calp2 * _) ∧ _ = (begun g lat1 lat2 d).1.salp1 * _ ∧
    _ = -((begun g lat1 lat2 d).1.calp1 * _) at q2
  change _ → _ = (begun g lat1 lat2 d).1.salp1 * _ ∧ _ = (begun g lat1 lat2 d).1.calp1 * _ ∧ _ = (begun g lat1 lat2 d).1.salp2 * _ ∧
    _ = (begun g lat1 lat2 d).1.calp2 * _ at q3
  obtain ⟨S, hS⟩ : ∃ S, S = farS g lat1 lat2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = farC g lat1 lat2 := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = nearS g lat1 lat2 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = nearC g lat1 lat2 := ⟨_, rfl⟩
  have eps := z6_ep_small hf
  obtain ⟨ep, hep⟩ : ∃ ep, ep = f * (2 - f) / (1 - f) ^ 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (S + S') ^ 2 / ((S + S') ^ 2 + (C + C') ^ 2) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = √(1 + g.ep2 * ((S + S') ^ 2 / ((S + S') ^ 2 + (C + C') ^ 2))) := ⟨_, rfl⟩
  have hD' := hD
  rw [hg.second] at hD'
  have gg : (1 - f) ^ 2 * (1 + ep) = 1 := by rw [hep]; field_simp; ring
  have cF : 0 < C := by rw [hC]; exact p1
  have cN : 0 < C' := by rw [hC']; exact p2
  have cFN : C ≤ C' := by
    have : S' ^ 2 ≤ S ^ 2 := by rw [← sq_abs S', ← neg_sq S, hS, hS']; exact pow_le_pow_left₀ (abs_nonneg _) le 2
    rw [← hS, ← hC] at u1
    rw [← hS', ← hC'] at u2
    exact (pow_le_pow_iff_left₀ cF.le cN.le two_ne_zero).mp (by linarith)
  have PQ : 0 < (S + S') ^ 2 + (C + C') ^ 2 := by positivity
  have M0 : 0 ≤ m := by rw [hm]; positivity
  have M1 : m ≤ 1 := by rw [hm, div_le_one PQ]; linarith [sq_nonneg (C + C')]
  have gD : (99 / 100) ^ 2 ≤ ((1 - f) * D) ^ 2 := by
    have root : 0 ≤ 1 + ep * m := by
      have := abs_le.mp (eps.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
      rw [← hep] at this
      linarith [mul_nonneg M0 (show 0 ≤ ep + 3 / 100 by linarith [this.1])]
    rw [mul_pow, hD', ← hep, ← hm, sq_sqrt root]
    have e : (1 - f) ^ 2 * (1 + ep * m) = (1 - m) * (1 - f) ^ 2 + m := by linear_combination m * gg
    rw [e]
    have q : (99 / 100) ^ 2 ≤ (1 - f) ^ 2 := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left q (show 0 ≤ 1 - m by linarith)]
  have D0 : 0 ≤ D := by rw [hD]; exact sqrt_nonneg _
  have gD1 : 99 / 100 ≤ (1 - f) * D := (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).mp gD
  have Dpos : 0 < (1 - f) * D := by linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω = |d| * (π / 180) / (g.f1 * D) := ⟨_, rfl⟩
  have hω' : (1 - f) * D * ω = |d| * (π / 180) := by rw [hω, hg.axes]; exact mul_div_cancel₀ _ Dpos.ne'
  have o0 : 0 < ω := by rw [hω, hg.axes]; positivity
  have st := z6_start_short g S C √(1 + g.ep2 * (S * S)) S' C' √(1 + g.ep2 * (S' * S')) (|d| * (π / 180)) (sin (|d| * (π / 180)))
      (cos (|d| * (π / 180)))
    D ω #[0, 0, 0, 0, 0, 0, 0] hD hω
  have same : g.inverse_start S C √(1 + g.ep2 * (S * S)) S' C' √(1 + g.ep2 * (S' * S')) (|d| * (π / 180)) (sin (|d| * (π / 180)))
      (cos (|d| * (π / 180)))
    #[0, 0, 0, 0, 0, 0, 0] = begun g lat1 lat2 d := by rw [hS, hC, hS', hC']; rfl
  simp only [same] at st
  obtain ⟨⟨z1, z2, z3⟩, z4, z5, z6, zz⟩ := st short
  rw [← hS] at sF
  rw [← hS, ← hC] at u1
  rw [← hS', ← hC'] at u2
  rw [← hS, ← hS'] at le
  rw [← hS] at S1
  rw [← hS'] at S2
  rw [← hC] at C1
  rw [← hC'] at C2
  obtain ⟨H, hH⟩ : ∃ H, H = √((C' * sin ω) ^ 2 + (C * S' - S * C' * cos ω) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = S * S' + C * C' * cos ω := ⟨_, rfl⟩
  have H2 : H ^ 2 = (C' * sin ω) ^ 2 + (C * S' - S * C' * cos ω) ^ 2 := by rw [hH]; exact sq_sqrt (by positivity)
  have uo := sin_sq_add_cos_sq ω
  have HZ : H ^ 2 + Z ^ 2 = 1 := by
    rw [H2, hZ]
    linear_combination C' ^ 2 * uo + (C' ^ 2 * cos ω ^ 2 + S' ^ 2) * u1 + u2
  have H' : √((C * sin ω) ^ 2 + (C * S' * cos ω - S * C') ^ 2) = H := by
    rw [hH]; congr 1
    linear_combination (C ^ 2 * S' ^ 2 - S ^ 2 * C' ^ 2) * uo + sin ω ^ 2 * (-C ^ 2 * u2 + C' ^ 2 * u1)
  have H0 : 0 ≤ H := by rw [hH]; exact sqrt_nonneg _
  rw [← hH] at z4 z5 zz
  have H7 : H ≤ 7e-8 := z4.le.trans et
  have Z0 : 7 / 10 ≤ Z := by
    have b1 : 0 ≤ S' * C - C' * S := by
      have := mul_le_mul le cFN cF.le (by linarith)
      have q := (abs_le.mp (show |S'| ≤ |S'| from le_rfl)).1
      linarith [mul_le_mul_of_nonneg_right q cF.le]
    have b2 : (C' * C + S' * S) ^ 2 + (S' * C - C' * S) ^ 2 = 1 := by linear_combination (C' ^ 2 + S' ^ 2) * u1 + u2
    have b3 : (S' * C - C' * S) ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
    have b4 : 86 / 100 ≤ C' * C + S' * S := (pow_le_pow_iff_left₀ (by norm_num) z1 two_ne_zero).mp (by linarith)
    have b5 : C' * ω ≤ 506 / 1000 := by
      have : C' * ((1 - f) * D * ω) < 1 / 2 := by rw [hω']; exact z3
      have q := mul_le_mul_of_nonneg_right gD1 (mul_pos cN o0).le
      linarith
    have b6 := one_sub_sq_div_two_le_cos (x := ω)
    have b7 : (C' * ω) ^ 2 ≤ (506 / 1000) ^ 2 := by gcongr
    have b8 : C * C' * (1 - cos ω) ≤ C' * C' * (ω ^ 2 / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right cFN cN.le) (by linarith) (by linarith [cos_le_one ω]) (by positivity)
    rw [hZ]
    linarith
  have o1 : ω < π := by
    rcases le_or_gt (cos ω) 0 with q | q
    · have CH : C' ^ 2 ≤ H ^ 2 := by
        have a1 : Z ≤ S * S' := by rw [hZ]; linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos cF cN).le q]
        have a2 : Z ^ 2 ≤ S' ^ 2 := by
          have : Z ^ 2 ≤ (S * S') ^ 2 := by gcongr
          rw [mul_pow] at this
          have q : S ^ 2 * S' ^ 2 = S' ^ 2 - C ^ 2 * S' ^ 2 := by linear_combination S' ^ 2 * u1
          linarith [mul_nonneg (sq_nonneg C) (sq_nonneg S')]
        linarith
      have HH : H ^ 2 ≤ 7e-8 ^ 2 := by gcongr
      have CC : C ^ 2 ≤ C' ^ 2 := by gcongr
      have one : 1 - m ≤ 5e-15 := by
        have e : (1 - m) * ((S + S') ^ 2 + (C + C') ^ 2) = (C + C') ^ 2 := by rw [hm]; field_simp; ring
        have b1 : (C + C') ^ 2 ≤ 2 * C ^ 2 + 2 * C' ^ 2 := by linarith [sq_nonneg (C - C')]
        have b2 : 0 ≤ S * S' := by
          by_contra z
          have : Z < 0 := by rw [hZ]; linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos cF cN).le q]
          linarith
        have b3 : 398 / 100 ≤ (S + S') ^ 2 + (C + C') ^ 2 := by
          have a3 : Z ≤ S * S' := by rw [hZ]; linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos cF cN).le q]
          have a4 : 999 / 1000 ≤ Z := (pow_le_pow_iff_left₀ (by norm_num) (by linarith) two_ne_zero).mp (by norm_num at HH ⊢; linarith)
          linarith [mul_pos cF cN]
        have b4 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 1 - m by linarith)
        norm_num at HH ⊢
        linarith
      have big : 1 - 6e-17 ≤ (1 - f) * D := by
        have root : 0 ≤ 1 + ep * m := by
          have := abs_le.mp (eps.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
          rw [← hep] at this
          linarith [mul_nonneg M0 (show 0 ≤ ep + 3 / 100 by linarith [this.1])]
        have e : ((1 - f) * D) ^ 2 = 1 - (1 - m) * (1 - (1 - f) ^ 2) := by
          rw [mul_pow, hD', ← hep, ← hm, sq_sqrt root]; linear_combination m * gg
        have b5 : (1 - m) * (1 - (1 - f) ^ 2) ≤ 5e-15 * (2 / 100) := by
          rcases le_total 0 (1 - (1 - f) ^ 2) with w | w
          · exact mul_le_mul one (by nlinarith) w (by norm_num)
          · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) w).trans (by norm_num)
        refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).mp ?_
        rw [e]; norm_num at b5 ⊢; linarith
      rw [hω, hg.axes, div_lt_iff₀ Dpos]
      have b6 : |d| * (π / 180) ≤ π * (1 - 1e-16) := by
        have := mul_le_mul_of_nonneg_right d1 dg.le
        linarith
      have b7 := mul_le_mul_of_nonneg_left big pi_pos.le
      have := pi_pos
      norm_num at b6 b7 ⊢
      linarith
    · by_contra z
      have b5 : ω * (99 / 100) ≤ π := by
        have b6 : |d| * (π / 180) ≤ π := by
          have := mul_le_mul_of_nonneg_right d1 dg.le
          have := pi_pos
          norm_num at *; linarith
        linarith [mul_le_mul_of_nonneg_left gD1 o0.le]
      have := cos_neg_of_pi_div_two_lt_of_lt (x := ω) (by linarith [pi_pos]) (by linarith [pi_pos])
      linarith
  have so := sin_pos_of_pos_of_lt_pi o0 o1
  obtain ⟨z7, z8, z9, z10⟩ := zz (mul_pos cN so)
  rw [H'] at z9 z10
  rw [← hZ] at z5
  obtain ⟨s', L', lk, l1, l2, l3, l4⟩ := z6_short_arc hf sF cF cN u1 u2 o0 o1 hZ Z0 hH z5 (H7.trans (by norm_num)) hD'
  rw [← z7, ← z8, ← z9, ← z10] at lk
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (begun g lat1 lat2 d).1.sig12 := ⟨_, rfl⟩
  rw [← hσ] at q1 l1 l2 l3 l4
  have σ7 : σ ≤ 1e-7 := by linarith
  have fa := abs_nonneg f
  have n6 : 0 ≤ |f / (2 - f)| ^ 6 := by positivity
  have n7 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  have fn : |f| * |f / (2 - f)| ^ 6 ≤ 201 / 100 * |f / (2 - f)| ^ 7 := by
    have := mul_le_mul_of_nonneg_right (z6_flat_third hf) n6
    calc _ ≤ _ := this
      _ = _ := by ring
  have e1 : 225 / 100 * |f| * σ ^ 2 + 11 * |f / (2 - f)| ^ 7 * σ ≤ 3e-14 * |f| + |f / (2 - f)| ^ 7 := by
    have a1 : σ ^ 2 ≤ 1e-7 ^ 2 := by gcongr
    have a2 := mul_le_mul_of_nonneg_left a1 fa
    have a3 := mul_le_mul_of_nonneg_left σ7 n7
    norm_num at a2 a3 ⊢
    linarith
  have e2 : 228 / 100 * |f| * σ * (π * H) + 36 * |f| * |f / (2 - f)| ^ 6 * σ ≤ 6e-14 * |f| + |f / (2 - f)| ^ 7 := by
    have a1 : σ * (π * H) ≤ 1e-7 * (3.15 * 7e-8) :=
      mul_le_mul σ7 (mul_le_mul (by linarith [pi_lt_d2]) H7 H0 (by norm_num)) (by have := pi_pos; positivity) (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left a1 fa
    have a3 := mul_le_mul_of_nonneg_left σ7 (mul_nonneg fa n6)
    norm_num at a2 a3 ⊢
    linarith
  have W1 : (if d < 0 then (-1 : ℝ) else 1) = 1 ∨ (if d < 0 then (-1 : ℝ) else 1) = -1 := by split_ifs <;> simp
  have W2 : |if d < 0 then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
  have dd : |d| * (if d < 0 then (-1 : ℝ) else 1) = d := by
    split_ifs with w
    · rw [abs_of_neg w]; ring
    · rw [abs_of_nonneg (not_lt.mp w)]; ring
  rw [S1, S2] at lk
  have v4 := lk.signs σs W1
  rw [C1, C2] at v4
  have b0 : 0 < a * (1 - f) := mul_pos ha g0
  have len : sol.s12 / (a * (1 - f)) = σ * D := by
    simp only [sol]; rw [q1, hg.polar, z6]; field_simp
  have spos : 0 ≤ sol.s12 := by
    have : sol.s12 = σ * D * (a * (1 - f)) := by rw [← len]; field_simp
    rw [this]; positivity
  have lon : ∀ x, 0 ≤ x → x ≤ C' → |L' * (if d < 0 then (-1 : ℝ) else 1) - d * (π / 180)| * x ≤ 6e-14 * |f| + |f / (2 - f)| ^ 7 := by
    intro x x0 xC
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = if d < 0 then -1 else 1 := ⟨_, rfl⟩
    rw [← hw] at dd W2 ⊢
    have e : L' * w - d * (π / 180) = (L' - (1 - f) * D * ω) * w := by rw [hω']; linear_combination (π / 180) * dd
    rw [e, abs_mul, W2, mul_one]
    exact (mul_le_mul_of_nonneg_left xC (abs_nonneg _)).trans (l2.trans e2)
  refine ⟨spos, s', L' * (if d < 0 then (-1 : ℝ) else 1), ?_, by rw [len]; exact l1.trans e1, ?_⟩
  · by_cases c : |lat1| < |lat2|
    · obtain ⟨y1, y2, y3, y4⟩ := q2 c
      simp only [sol]
      rw [y1, y2, y3, y4]
      have fe : far lat1 lat2 = lat2 := if_pos c
      have ne : near lat1 lat2 = lat1 := if_pos c
      rw [fe, ne] at v4
      exact v4.back
    · obtain ⟨y1, y2, y3, y4⟩ := q3 c
      simp only [sol]
      rw [y1, y2, y3, y4]
      have fe : far lat1 lat2 = lat1 := if_neg c
      have ne : near lat1 lat2 = lat2 := if_neg c
      rw [fe, ne] at v4
      exact v4
  · have t0 : (0 : ℝ) < tiny := by
      unfold tiny
      exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
    refine lon _ (t0.le.trans c2) ?_
    unfold far at C1
    unfold near at C2
    by_cases c : |lat1| < |lat2|
    · rw [if_pos c] at C1; rw [← C1]; exact cFN
    · rw [if_neg c] at C2; rw [← C2]

theorem z6_azimuth {x y : ℝ} (u : x ^ 2 + y ^ 2 = 1) : sin (atan2dx x y * (π / 180)) = x ∧ cos (atan2dx x y * (π / 180)) = y := by
  have nz : y ≠ 0 ∨ x ≠ 0 := by
    by_contra q
    rw [not_or, not_not, not_not] at q
    rw [q.1, q.2] at u; norm_num at u
  obtain ⟨y1, y2⟩ := x3_d_atan x y nz
  rw [add_comm, u, sqrt_one, div_one] at y1 y2
  exact ⟨y2, y1⟩

/-- There and back over a short line of `inverse_start`. -/
theorem z6_short_there_and_back (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (et : g.etol2 ≤ 7e-8) (ha : 0 < a) (hf : |f| ≤ 1 / 100)
    (lat1 lon1 lat2 lon2 d : ℝ)
    (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2)
    (hne : ¬ (lat1 = 0 ∧ lat2 = 0)) (hd : (ang_diff lon1 lon2).1 = d) (d0 : d ≠ 0) (d1 : |d| ≤ 180 * (1 - 1e-16)) (short : ShortLine g lat1 lat2 d)
    (s az la lo : ℝ) (there : g.inverse lat1 lon1 lat2 lon2 = (s, az)) (again : g.direct lat1 lon1 az s = (la, lo)) :
    0 ≤ s ∧ |(la - lat2) * (π / 180)| ≤ 247 * |f / (2 - f)| ^ 7 + 4e-14 * |f| ∧
      (26000 * |f / (2 - f)| ^ 7 + 4e-12 * |f| ≤ cos (lat2 * (π / 180)) → ∃ k : ℤ,
        |(lo - lon2 - 360 * k) * (π / 180)| ≤ (254 * |f / (2 - f)| ^ 7 + 1e-13 * |f|) / cos (lat2 * (π / 180))) := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  obtain ⟨spos, s', L', lk, l1, l2⟩ := z6_short_link g a f hg et ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 hne hd d0 d1 short
  have u := lk.unit (x3_d_reduced_one g0.ne') (lt_of_lt_of_le t0 c1)
  obtain ⟨sol, hsol⟩ : ∃ sol, sol = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := ⟨_, rfl⟩
  have e : g.inverse lat1 lon1 lat2 lon2 = (sol.s12, atan2dx sol.salp1 sol.calp1) := by rw [hsol]; rfl
  rw [← hsol] at lk u l1 spos
  rw [there, Prod.mk.injEq] at e
  obtain ⟨y2, y1⟩ := z6_azimuth u
  rw [← e.2] at y1 y2
  rw [← y1, ← y2] at lk
  rw [← e.1] at l1 spos
  have key := z6_direct_near g a f hg ha hf lat1 lon1 az lat2 _ _ _ _ _ _ h1 c1 h2 (lt_of_lt_of_le t0 c2) lk l1
  rw [mul_div_cancel₀ _ (mul_pos ha g0).ne', again] at key
  have fa := abs_nonneg f
  have n7 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  refine ⟨spos, key.1.trans (by norm_num; linarith), fun wide => ?_⟩
  have wide' : 25000 * |f / (2 - f)| ^ 7 + 110 * (3e-14 * |f| + |f / (2 - f)| ^ 7) ≤ cos (lat2 * (π / 180)) := by
    refine le_trans ?_ wide; norm_num; linarith
  obtain ⟨k, hk⟩ := key.2 wide'
  obtain ⟨-, ⟨j, hj⟩, -⟩ := ang_diff_spec lon1 lon2
  rw [hd] at hj
  refine ⟨k - j, ?_⟩
  by_cases cz : 0 < cos (lat2 * (π / 180))
  · have low := z6_cos_reduced_low hf cz
    have near : |L' - d * (π / 180)| ≤ 101 / 100 * (6e-14 * |f| + |f / (2 - f)| ^ 7) / cos (lat2 * (π / 180)) := by
      rw [le_div_iff₀ cz]
      calc _ ≤ |L' - d * (π / 180)| * (101 / 100 * cosReduced (1 - f) lat2) := mul_le_mul_of_nonneg_left low (abs_nonneg _)
        _ ≤ _ := by linarith
    have e : (lo - lon2 - 360 * ((k - j : ℤ) : ℝ)) * (π / 180) = (L' - d * (π / 180)) + (lo * (π / 180) - (lon1 * (π / 180) + L' + 2 * π * k)) := by
      push_cast
      linear_combination (π / 180) * hj
    rw [e]
    refine ((abs_add_le _ _).trans (add_le_add near hk)).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num; linarith) cz.le
  · have z : |f| = 0 := by norm_num at wide; linarith
    have f00 : f = 0 := abs_eq_zero.mp z
    exfalso
    have : 0 < cosReduced (1 - f) lat2 := lt_of_lt_of_le t0 c2
    unfold cosReduced at this
    exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp cz) (sqrt_nonneg _)))

/-- **There and back along the equator**: both places on it, less than `180 (1 - f)` degrees of longitude apart on an oblate ellipsoid, less than
180 on a prolate one. The place comes back exactly, by whole turns. -/
theorem z6_equator_there_and_back (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (gga : g.a = a) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lon1 lon2 d : ℝ)
    (hd : (ang_diff lon1 lon2).1 = d) (d0 : d ≠ 0) (d1 : |d| < 180) (df : f ≤ 0 ∨ f * 180 ≤ 180 - |d|)
    (s az la lo : ℝ) (there : g.inverse 0 lon1 0 lon2 = (s, az)) (again : g.direct 0 lon1 az s = (la, lo)) :
    s = a * (|d| * (π / 180)) ∧ la = 0 ∧ ∃ k : ℤ, lo = lon2 + 360 * k := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have h := FullF1.inverse_solution_equator g lon1 lon2 d hd d0 d1 (by rw [hg.flat]; exact df)
  obtain ⟨sol, hsol⟩ : ∃ sol, sol = g.inverse_solution 0 lon1 0 lon2 (GEOD_DISTANCE (α := ℝ)) := ⟨_, rfl⟩
  have e : g.inverse 0 lon1 0 lon2 = (sol.s12, atan2dx sol.salp1 sol.calp1) := by rw [hsol]; rfl
  simp only [← hsol, gga] at h
  obtain ⟨m1, m2, m3, -, -⟩ := h
  rw [there, Prod.mk.injEq, m1, m2, m3] at e
  have dd : |d| * (if d < 0 then (-1 : ℝ) else 1) = d := by
    split_ifs with w
    · rw [abs_of_neg w]; ring
    · rw [abs_of_nonneg (not_lt.mp w)]; ring
  have ww : (if d < 0 then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = if d < 0 then -1 else 1 := ⟨_, rfl⟩
  rw [← hw] at e dd ww
  obtain ⟨y2, y1⟩ := z6_azimuth (x := w) (y := 0) (by rw [ww]; ring)
  rw [← e.2] at y1 y2
  have t1 : (tiny : ℝ) ≤ 1 := by
    unfold tiny
    exact sqrt_le_one.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have cr : cosReduced (1 - f) 0 = 1 := by simp [cosReduced]
  have sr : sinReduced (1 - f) 0 = 0 := by simp [sinReduced]
  have w0 : w ≠ 0 := by intro z; rw [z] at ww; norm_num at ww
  have b0 : a * (1 - f) ≠ 0 := (mul_pos ha g0).ne'
  obtain ⟨r1, k, r2⟩ := z6_direct_exact g a f hg ha hf 0 lon1 az (s / (a * (1 - f))) w 0 0 (by norm_num) (by rw [cr]; exact t1) le_rfl
      (fun _ => rfl) w0
    (by rw [ww]; ring) (by rw [y2, cr, mul_one]) (by rw [sr, zero_mul]) (by rw [y1]; ring)
  rw [mul_div_cancel₀ _ b0, again] at r1 r2
  have th : third ((0 : ℝ) ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) = 0 := by simp [third]
  have sc (t : ℝ) : series (C1 0) t = 0 ∧ series (C1p 0) t = 0 ∧ series5 (C3 0 (f / (2 - f))) t = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [series, series5, C1, C1p, C3, c1, c1p, c3, ev, Finset.sum_range_succ]
  have A1' : A1 0 = 1 := by simp [A1]
  have A3' : A3 0 (f / (2 - f)) = 1 := by simp [A3, a3, ev]
  simp only [th, (sc _).1, (sc _).2.1, A1', zero_add, add_zero, div_one] at r1 r2
  refine ⟨e.1, ?_, ?_⟩
  · rw [r1, zero_mul, x3_d_atan2dx_eq _ _ (Or.inl ?_)]
    · have : 0 < (1 - f) * cosB w 0 (s / (a * (1 - f))) := mul_pos g0 (by unfold cosB; rw [zero_mul, ww]; norm_num)
      rw [show (⟨(1 - f) * cosB w 0 (s / (a * (1 - f))), 0⟩ : ℂ) = (((1 - f) * cosB w 0 (s / (a * (1 - f))) : ℝ) : ℂ) from rfl,
          Complex.arg_ofReal_of_nonneg this.le,
        zero_div]
    · exact (mul_pos g0 (by unfold cosB; rw [zero_mul, ww]; norm_num)).ne'
  · obtain ⟨-, ⟨j, hj⟩, -⟩ := ang_diff_spec lon1 lon2
    rw [hd] at hj
    refine ⟨k - j, ?_⟩
    have ls : lonSphere w 0 0 (s / (a * (1 - f))) = w * (s / (a * (1 - f))) := by
      unfold lonSphere cosB
      simp only [zero_mul, ww]
      simp
      ring
    have L : lonT f 0 (f / (2 - f)) w 0 0 (s / (a * (1 - f))) = d * (π / 180) := by
      unfold lonT seriesLon
      rw [ls, (sc _).2.2, (sc _).2.2, A3', e.1]
      field_simp
      linear_combination (π * (1 - f)) * dd
    rw [L] at r2
    have p : π / 180 ≠ 0 := by positivity
    refine mul_right_cancel₀ p ?_
    rw [r2]
    push_cast
    linear_combination (π / 180) * hj

end ProjModel.Z6Geod
