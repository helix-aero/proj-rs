import ProjProofs.Projections.Z6GeodInverseJ

/-! # `geodesic`: there and back along a meridian -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_third_flat {f : ℝ} (hf : |f| ≤ 1 / 100) : third (1 ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) = f / (2 - f) := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have h2 : (2 : ℝ) - f ≠ 0 := by linarith
  have r : √(1 + 1 ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) = 1 / (1 - f) := by
    rw [show 1 + 1 ^ 2 * (f * (2 - f) / (1 - f) ^ 2) = (1 / (1 - f)) ^ 2 by field_simp; ring, sqrt_sq (by positivity)]
  unfold third
  rw [r, div_eq_div_iff ?_ h2]
  · field_simp; ring
  · have : 2 * (1 + 1 / (1 - f)) + 1 ^ 2 * (f * (2 - f) / (1 - f) ^ 2) = ((2 - f) / (1 - f)) ^ 2 := by field_simp; ring
    rw [this]; positivity

/-- An arc of meridian between two places given by their reduced latitudes: `q` is 1 toward the north at the first place and `-1` toward the south,
`κ` is 1 when both places have the longitude of the first and `-1` when the arc goes over a pole. Its length is `s` within `δ`, in polar half-axes.
-/
def Mer (f sb1 cb1 q sb2 cb2 κ s δ : ℝ) : Prop :=
  ∃ t1 t2 : ℝ, sin t1 = sb1 ∧ cos t1 = cb1 * q ∧ sin t2 = sb2 ∧ cos t2 = cb2 * (q * κ) ∧ |t2 - t1| ≤ π ∧
    |s - (seriesLength (f / (2 - f)) t2 - seriesLength (f / (2 - f)) t1)| ≤ δ

theorem Mer.south {f sb1 cb1 q sb2 cb2 κ s δ : ℝ} (h : Mer f sb1 cb1 q sb2 cb2 κ s δ) : Mer f (-sb1) cb1 (-q) (-sb2) cb2 κ s δ := by
  obtain ⟨t1, t2, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨t1 + π, t2 + π, by rw [sin_add_pi, h1], by rw [cos_add_pi, h2]; ring, by rw [sin_add_pi, h3], by rw [cos_add_pi, h4]; ring,
    by rw [add_sub_add_right_eq_sub]; exact h5, by rw [(z6_length_turn _ t1 t2).1]; exact h6⟩

theorem Mer.back {f sb1 cb1 q sb2 cb2 κ s δ : ℝ} (hκ : κ = 1 ∨ κ = -1) (h : Mer f sb1 cb1 q sb2 cb2 κ s δ) : Mer f sb2 cb2
    (-(q * κ)) sb1 cb1 κ s δ := by
  obtain ⟨t1, t2, h1, h2, h3, h4, h5, h6⟩ := h
  have κκ : κ * κ = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  refine ⟨π - t2, π - t1, by rw [sin_pi_sub, h3], by rw [cos_pi_sub, h4]; ring, by rw [sin_pi_sub, h1], ?_,
    by rw [show π - t1 - (π - t2) = t2 - t1 by ring]; exact h5, by rw [(z6_length_turn _ t1 t2).2]; exact h6⟩
  rw [cos_pi_sub, h2]; linear_combination (cb1 * q) * κκ

set_option maxHeartbeats 1000000 in
/-- **What `inverse_solution` answers on a meridian**: two places off the poles, of the same longitude or of opposite longitudes; then, on a prolate
ellipsoid, the sum of the tangents of the latitudes must be at least 1/4, that is the second place must not be near the antipode of the first. The
azimuth is north or south, and the length is that of the arc of meridian. -/
theorem z6_meridian_arc (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (gn : g.n = f / (2 - f)) (ha : 0 < a) (hf : |f| ≤ 1 / 100)
    (lat1 lon1 lat2 lon2 d κ : ℝ)
    (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2)
    (hd : (ang_diff lon1 lon2).1 = d) (hκ : d = 0 ∧ κ = 1 ∨ |d| = 180 ∧ κ = -1)
    (anti : κ = -1 → 0 ≤ f ∨ 1 / 4 ≤ |tan (lat1 * (π / 180)) + tan (lat2 * (π / 180))|) :
    let sol := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
    0 ≤ sol.s12 ∧ sol.salp1 = 0 ∧ (sol.calp1 = 1 ∨ sol.calp1 = -1) ∧
      Mer f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) sol.calp1 (sinReduced (1 - f) lat2) (cosReduced (1 - f) lat2) κ
          (sol.s12 / (a * (1 - f))) 1e-90 := by
  intro sol
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have sc : sin (|d| * (π / 180)) = 0 ∧ cos (|d| * (π / 180)) = κ := by
    rcases hκ with ⟨h, k⟩ | ⟨h, k⟩
    · rw [h, k]; simp
    · rw [h, k, show (180 : ℝ) * (π / 180) = π by ring]; exact ⟨sin_pi, cos_pi⟩
  have hκ' : κ = 1 ∨ κ = -1 := by rcases hκ with ⟨-, k⟩ | ⟨-, k⟩ <;> simp [k]
  have κκ : κ ^ 2 = 1 := by rcases hκ' with h | h <;> rw [h] <;> norm_num
  obtain ⟨S1, K1, S2, K2, sF, p1, p2, u1, u2, le, hp, n1, n2, m1, m2, a1, a2, -⟩ := z6_frame g a f hg hf lat1 lat2 h1 h2 c1 c2
  obtain ⟨σs, -, -⟩ := z6_south_sign lat1 lat2
  obtain ⟨S, hS⟩ : ∃ S, S = farS g lat1 lat2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = farC g lat1 lat2 := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = nearS g lat1 lat2 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = nearC g lat1 lat2 := ⟨_, rfl⟩
  rw [← hS] at sF u1 le S1 n1 a1 a2
  rw [← hC] at p1 u1 K1 n1 m1 a1 a2
  rw [← hS'] at u2 le S2 n2 a1 a2
  rw [← hC'] at p2 u2 K2 n2 m2 a1 a2
  have cFN : C ≤ C' := by
    have : S' ^ 2 ≤ S ^ 2 := by rw [← sq_abs S', ← neg_sq S]; exact pow_le_pow_left₀ (abs_nonneg _) le 2
    exact (pow_le_pow_iff_left₀ p1.le p2.le two_ne_zero).mp (by linarith)
  have κa : |κ| = 1 := by rcases hκ' with h | h <;> rw [h] <;> norm_num
  have X0 : 0 ≤ κ * C * S' - S * C' := by
    have : |κ * C * S'| ≤ -S * C' := by
      rw [abs_mul, abs_mul, κa, one_mul, abs_of_pos p1, mul_comm]
      exact mul_le_mul le cFN p1.le (by linarith)
    linarith [(abs_le.mp this).1]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Complex.arg ⟨κ * C * C' + S * S', max 0 (κ * C * S' - S * C')⟩ := ⟨_, rfl⟩
  have tr : cos σ = κ * C * C' + S * S' ∧ sin σ = κ * C * S' - S * C' := by
    have one : (κ * C * C' + S * S') ^ 2 + (κ * C * S' - S * C') ^ 2 = 1 := by
      linear_combination (C ^ 2 * (C' ^ 2 + S' ^ 2)) * κκ + (C' ^ 2 + S' ^ 2) * u1 + u2
    have nz : κ * C * C' + S * S' ≠ 0 ∨ κ * C * S' - S * C' ≠ 0 := by
      by_contra q
      rw [not_or, not_not, not_not] at q
      rw [q.1, q.2] at one; norm_num at one
    obtain ⟨b1, b2⟩ := x3_t_atan _ _ nz
    rw [num_atan2, one, sqrt_one, div_one] at b1 b2
    rw [hσ, max_eq_right X0]
    exact ⟨b1, b2⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; exact Complex.arg_nonneg_iff.mpr (le_max_left _ _)
  have σ1 : σ ≤ π := by rw [hσ]; exact Complex.arg_le_pi _
  obtain ⟨t1, st1, ct1⟩ := x3_j_unit (y := S) (x := κ * C) (Or.inr (mul_ne_zero (by rcases hκ' with h | h <;> rw [h] <;> norm_num) p1.ne'))
  have u1' : S ^ 2 + (κ * C) ^ 2 = 1 := by linear_combination C ^ 2 * κκ + u1
  simp only [norm2, id_run, id_pure, num_hypot, num_div, u1', sqrt_one, div_one] at st1 ct1
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = t1 + σ := ⟨_, rfl⟩
  have gap : t2 - t1 = σ := by rw [ht2]; ring
  have st2 : sin t2 = S' := by rw [ht2, sin_add, st1, ct1, tr.1, tr.2]; linear_combination S' * u1' 
  have ct2 : cos t2 = C' := by rw [ht2, cos_add, st1, ct1, tr.1, tr.2]; linear_combination C' * u1'
  have small := z6_third_small hf
  have e1 : 1 - f / (2 - f) ≠ 0 := by have := (abs_le.mp small).2; intro z; linarith
  obtain ⟨l, hl⟩ : ∃ l, l = (g.lengths g.n σ ⟨S, κ * C, √(1 + g.ep2 * (S * S))⟩ ⟨S', C', √(1 + g.ep2 * (S' * S'))⟩
      (C, C') 3 #[0, 0, 0, 0, 0, 0, 0]).1 := ⟨_, rfl⟩
  have hl' := hl
  rw [gn, ← st1, ← ct1, ← st2, ← ct2, ← gap] at hl'
  have l1 : l.s12b = seriesLength (f / (2 - f)) t2 - seriesLength (f / (2 - f)) t1 := by rw [hl']; exact z6_lengths_distance g e1 t1 t2 _ _ _ rfl
  have grow := z6_length_grows le_rfl small t1 t2 (by linarith)
  have l10 : 0 ≤ l.s12b := by rw [l1]; linarith
  have l2 : 0 ≤ l.m12b := by
    obtain ⟨J, j1, jp, j2⟩ := z6_lengths_reduced g small t1 t2 √(1 + g.ep2 * (sin t1 * sin t1)) √(1 + g.ep2 * (sin t2 * sin t2)) (by linarith)
        (C, cos t2)
      (c := #[0, 0, 0, 0, 0, 0, 0]) rfl
    rw [hl']
    rw [gap] at j1 jp
    refine le_of_le_of_eq ?_ j2.symm
    rw [st1, ct1, st2, ct2, hg.second]
    refine z6_reduced_positive hf (z6_ep_small hf) sF p1 p2 u1 u2 le hκ' σ0 σ1 tr.2 tr.1 j1 fun k => ?_
    rcases anti k with f0 | an
    · rcases le_or_gt σ (29 / 10) with w | w
      · exact Or.inr (Or.inl w)
      · refine Or.inl (jp (div_nonneg f0 (by linarith [(abs_le.mp hf).2])) (by linarith) ?_)
        rw [← sin_pi_sub, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
        exact (sin_le (by linarith)).trans (by linarith [pi_lt_d2])
    refine Or.inr (Or.inr ?_)
    have T (x : ℝ) (c : 0 < cosReduced (1 - f) x) : sinReduced (1 - f) x = cosReduced (1 - f) x * ((1 - f) * tan (x * (π / 180))) := by
      have D : 0 < cos (x * (π / 180)) := by
        unfold cosReduced at c
        by_contra z
        exact absurd c (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp z) (sqrt_nonneg _)))
      unfold sinReduced cosReduced
      rw [tan_eq_sin_div_cos, show ∀ c D v : ℝ, c / D * ((1 - f) * (v / c)) = (1 - f) * (c * (v / c)) / D from fun c D v => by
          ring, mul_div_cancel₀ _ D.ne']
    have sum : |tan (far lat1 lat2 * (π / 180)) + tan (near lat1 lat2 * (π / 180))| = |tan (lat1 * (π / 180)) + tan (lat2 * (π / 180))| := by
      unfold far near
      split_ifs
      · rw [add_comm]
      · rfl
    have X : κ * C * S' - S * C' = -(south lat1 lat2 *
        (C * C' * ((1 - f) * (tan (far lat1 lat2 * (π / 180)) + tan (near lat1 lat2 * (π / 180)))))) := by
      have tf := T (far lat1 lat2) (by rw [← K1]; exact p1)
      have tn := T (near lat1 lat2) (by rw [← K2]; exact p2)
      rw [← K1] at tf
      rw [← K2] at tn
      rw [k, S1, S2, tf, tn]; ring
    have σa : |south lat1 lat2| = 1 := by rcases σs with h | h <;> rw [h] <;> norm_num
    have : |κ * C * S' - S * C'| = C * C' * ((1 - f) * |tan (lat1 * (π / 180)) + tan (lat2 * (π / 180))|) := by
      rw [X, abs_neg, abs_mul, σa, one_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p1, abs_of_pos p2, abs_of_pos g0, sum]
    rw [tr.2, ← abs_of_nonneg X0, this]
    have q : 1 / 5 ≤ (1 - f) * |tan (lat1 * (π / 180)) + tan (lat2 * (π / 180))| := by
      have := mul_le_mul (show 99 / 100 ≤ 1 - f by linarith [(abs_le.mp hf).2]) an (by norm_num) g0.le
      linarith
    have := mul_le_mul_of_nonneg_left q (mul_pos p1 p2).le
    linarith
  obtain ⟨q1, q2, q3⟩ := z6_solution_meridian g lat1 lon1 lat2 lon2 d κ σ S C S' C' _ _ _ _ l
    h1 h2 hd sc.1 sc.2 hp (x3_d_sincosdx_eq _) (x3_d_sincosdx_eq _) n1 n2 m1 m2 a1 a2 hσ hl l10 l2
  have t0 : (0 : ℝ) < tiny ∧ (tiny : ℝ) ≤ 1e-100 := by
    unfold tiny
    refine ⟨sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific]), ?_⟩
    exact sqrt_le_iff.mpr ⟨by norm_num, by set_option exponentiation.threshold 400 in norm_num [num_ofScientific]⟩
  have b0 : 0 < a * (1 - f) := mul_pos ha g0
  have near0 : |sol.s12 / (a * (1 - f)) - (seriesLength (f / (2 - f)) t2 - seriesLength (f / (2 - f)) t1)| ≤ 1e-90 := by
    simp only [sol]
    rw [q1, hg.polar, mul_div_cancel_right₀ _ b0.ne', ← l1]
    split_ifs with q
    · rw [zero_sub, abs_neg, abs_of_nonneg l10, l1]
      have slow := z6_series_slow (z6_coefs small).1 t1 t2
      rw [gap, abs_of_nonneg σ0] at slow
      obtain ⟨-, -, A0, A1'⟩ := x3_j_size (le_refl |f / (2 - f)|) small t1
      have : seriesLength (f / (2 - f)) t2 - seriesLength (f / (2 - f)) t1 =
          A1 (f / (2 - f)) * (σ + (series (C1 (f / (2 - f))) t2 - series (C1 (f / (2 - f))) t1)) := by unfold seriesLength; rw [← gap]; ring
      rw [this]
      have : σ + (series (C1 (f / (2 - f))) t2 - series (C1 (f / (2 - f))) t1) ≤ 2 * (3 * 1e-100) := by linarith [(abs_le.mp slow).2, t0.2]
      calc _ ≤ A1 (f / (2 - f)) * (2 * (3 * 1e-100)) := mul_le_mul_of_nonneg_left this (by linarith)
        _ ≤ 102 / 100 * (2 * (3 * 1e-100)) := mul_le_mul_of_nonneg_right A1' (by norm_num)
        _ ≤ 1e-90 := by norm_num
    · rw [sub_self, abs_zero]; norm_num
  have s0 : 0 ≤ sol.s12 := by
    simp only [sol]; rw [q1, hg.polar]
    refine mul_nonneg ?_ b0.le
    split_ifs
    · exact le_rfl
    · exact l10
  have mer : Mer f S C κ S' C' κ (sol.s12 / (a * (1 - f))) 1e-90 :=
    ⟨t1, t2, st1, by rw [ct1]; ring, st2, by rw [ct2]; linear_combination -C' * κκ, by rw [gap, abs_of_nonneg σ0]; exact σ1, near0⟩
  have mer' : Mer f (sinReduced (1 - f) (far lat1 lat2)) C (κ * south lat1 lat2) (sinReduced (1 - f) (near lat1 lat2)) C' κ
      (sol.s12 / (a * (1 - f))) 1e-90 := by
    rcases σs with h | h
    · rw [S1, S2, h] at mer; rw [h]; simpa using mer
    · rw [S1, S2, h] at mer; rw [h]; simpa using mer.south
  rw [K1, K2] at mer'
  have signs : (κ * south lat1 lat2 = 1 ∨ κ * south lat1 lat2 = -1) ∧ (-south lat1 lat2 = 1 ∨ -south lat1 lat2 = -1) := by
    rcases hκ' with h | h <;> rcases σs with h' | h' <;> rw [h, h'] <;> norm_num
  refine ⟨s0, ?_⟩
  by_cases c : |lat1| < |lat2|
  · obtain ⟨z1, z2, -, -⟩ := q2 c
    have fe : far lat1 lat2 = lat2 := if_pos c
    have ne : near lat1 lat2 = lat1 := if_pos c
    have bk := mer'.back hκ'
    rw [fe, ne, show -(κ * south lat1 lat2 * κ) = -south lat1 lat2 by linear_combination -(south lat1 lat2) * κκ] at bk
    have z2' : sol.calp1 = -south lat1 lat2 := by simp only [sol]; rw [z2]; ring
    rw [z2']
    exact ⟨by simp only [sol]; rw [z1]; ring, signs.2, bk⟩
  · obtain ⟨z1, z2, -, -⟩ := q3 c
    have fe : far lat1 lat2 = lat1 := if_neg c
    have ne : near lat1 lat2 = lat2 := if_neg c
    rw [fe, ne] at mer'
    have z2' : sol.calp1 = κ * south lat1 lat2 := by simp only [sol]; rw [z2]
    rw [z2']
    exact ⟨by simp only [sol]; rw [z1]; ring, signs.1, mer'⟩

end ProjModel.Z6Geod
