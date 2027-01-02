import ProjProofs.Core.X3Geodesic

/-! # `geodesic`: an arc given by its two ends, and where the direct problem goes along it -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_length_grows {e n : ℝ} (he : |e| ≤ n) (hn : n ≤ 1 / 100) : ∀ x y, x ≤ y → 98 / 100 * (y - x) ≤ seriesLength e y - seriesLength e x := by
  have n0 : 0 ≤ n := (abs_nonneg e).trans he
  obtain ⟨e0, e1⟩ := abs_le.mp (he.trans hn)
  have slope (x : ℝ) : 98 / 100 ≤ ev e (cos (2 * x)) 0 speedP / (1 - e) := by
    have h2 := x3_p_small (n := 0) he (by simpa using n0) hn (abs_cos_le_one (2 * x)) 1 _ _ x3_p_centre
    simp only [x3_p_plus, ev] at h2
    push_cast at h2
    have := (abs_le.mp h2).1
    norm_num at this
    rw [le_div_iff₀ (by linarith)]
    linarith
  intro x y h
  have m : Monotone fun x => seriesLength e x - 98 / 100 * x := by
    refine monotone_of_hasDerivAt_nonneg (fun x => (x3_s_length_slope e x).fun_sub ((hasDerivAt_id x).const_mul (98 / 100))) fun x => ?_
    have := slope x
    simp only [Pi.zero_apply]
    linarith
  have := m h
  simp only at this
  linarith

theorem z6_length_apart {e n : ℝ} (he : |e| ≤ n) (hn : n ≤ 1 / 100) (t u : ℝ) : 98 / 100 * |u - t| ≤ |seriesLength e u - seriesLength e t| := by
  rcases le_total t u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact (z6_length_grows he hn t u h).trans (le_abs_self _)
  · rw [abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]; exact (z6_length_grows he hn u t h).trans (le_abs_self _)

theorem z6_arc_back {e n t τ η : ℝ} (he : |e| ≤ n) (hn : n ≤ 1 / 100) (ht : |τ - (t + series (C1 e) t)| ≤ η) :
    |τ + series (C1p e) τ - t| ≤ 240 * n ^ 7 + 105 / 100 * η := by
  have n0 : 0 ≤ n := (abs_nonneg e).trans he
  have bk := x3_s_back he hn τ
  obtain ⟨u, hu⟩ : ∃ u, u = τ + series (C1p e) τ := ⟨_, rfl⟩
  rw [← hu] at bk ⊢
  obtain ⟨-, -, a0, a1⟩ := x3_j_size he hn t
  have key := z6_length_apart he hn t u
  have same : seriesLength e u - seriesLength e t = A1 e * ((u + series (C1 e) u - τ) + (τ - (t + series (C1 e) t))) := by unfold seriesLength; ring
  rw [same, abs_mul, abs_of_pos (show 0 < A1 e by linarith)] at key
  have n7 : 0 ≤ n ^ 7 := by positivity
  have := mul_le_mul a1 ((abs_add_le _ _).trans (add_le_add bk ht)) (abs_nonneg _) (by norm_num)
  have := (abs_nonneg _).trans ht
  linarith

/-- The latitude in radians at the arc `t`. -/
noncomputable def latAt (g sa ca t : ℝ) : ℝ := arctan (ca * sin t / (g * cosB sa ca t))

theorem z6_cosB_low {g ep sa ca : ℝ} (N : Numbers g ep sa ca) (t u : ℝ) : cosB sa ca t - |u - t| ≤ cosB sa ca u := by
  have b (x : ℝ) : ‖-(ca ^ 2 * sin x * cos x) / cosB sa ca x‖ ≤ 1 := by
    obtain ⟨c0, c2⟩ := N.x3_cosB x
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos c0, div_le_one c0]
    have h1 : |ca * cos x| ≤ cosB sa ca x := abs_le_of_sq_le_sq (by rw [c2]; linarith [sq_nonneg sa]) c0.le
    have h2 : |ca * sin x| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [N.one, sq_nonneg sa, sin_sq_le_one x, sq_nonneg ca]) one_pos.le
    rw [show ca ^ 2 * sin x * cos x = (ca * sin x) * (ca * cos x) by ring, abs_mul]
    calc _ ≤ 1 * cosB sa ca x := mul_le_mul h2 h1 (abs_nonneg _) one_pos.le
      _ = _ := one_mul _
  have key := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (N.x3_slopes u).1.hasDerivWithinAt) (fun u _ => b u) (Set.mem_univ t) (Set.mem_univ u)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at key
  linarith [(abs_le.mp key).1]

theorem z6_lat_near {g ep sa ca : ℝ} (N : Numbers g ep sa ca) (g1 : 99 / 100 ≤ g) (g2 : g ≤ 101 / 100) (t u : ℝ) :
    |latAt g sa ca u - latAt g sa ca t| ≤ 102 / 100 * |u - t| := by
  have g0 := N.g0
  have d (x : ℝ) : HasDerivAt (latAt g sa ca) (g * (ca * cos x) / (cosB sa ca x * ((g * cosB sa ca x) ^ 2 + (ca * sin x) ^ 2))) x := by
    obtain ⟨c0, c2⟩ := N.x3_cosB x
    have h := (((hasDerivAt_sin x).const_mul ca).fun_div ((N.x3_slopes x).1.const_mul g) (mul_pos g0 c0).ne').arctan
    refine h.congr_deriv ?_
    have p : 0 < (g * cosB sa ca x) ^ 2 + (ca * sin x) ^ 2 := by positivity
    have q : 1 + (ca * sin x / (g * cosB sa ca x)) ^ 2 = ((g * cosB sa ca x) ^ 2 + (ca * sin x) ^ 2) / (g * cosB sa ca x) ^ 2 := by field_simp
    have r : ca * cos x * (g * cosB sa ca x) - ca * sin x * (g * (-(ca ^ 2 * sin x * cos x) / cosB sa ca x)) = g * (ca * cos x) / cosB sa ca x := by
      have one : cosB sa ca x ^ 2 + (ca * sin x) ^ 2 = 1 := by rw [c2]; linear_combination ca ^ 2 * sin_sq_add_cos_sq x + N.one
      rw [eq_div_iff c0.ne']
      field_simp
      linear_combination ca * cos x * one
    rw [q, r]
    field_simp
  have b (x : ℝ) : ‖g * (ca * cos x) / (cosB sa ca x * ((g * cosB sa ca x) ^ 2 + (ca * sin x) ^ 2))‖ ≤ 102 / 100 := by
    obtain ⟨c0, c2⟩ := N.x3_cosB x
    have one : cosB sa ca x ^ 2 + (ca * sin x) ^ 2 = 1 := by rw [c2]; linear_combination ca ^ 2 * sin_sq_add_cos_sq x + N.one
    have p : 0 < (g * cosB sa ca x) ^ 2 + (ca * sin x) ^ 2 := by positivity
    have h1 : |ca * cos x| ≤ cosB sa ca x := abs_le_of_sq_le_sq (by rw [c2]; linarith [sq_nonneg sa]) c0.le
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos g0, abs_of_pos (mul_pos c0 p), div_le_iff₀ (mul_pos c0 p)]
    have h3 : g ≤ 102 / 100 * ((g * cosB sa ca x) ^ 2 + (ca * sin x) ^ 2) := by
      have s1 := sq_nonneg (ca * sin x)
      have s2 := sq_nonneg (cosB sa ca x)
      have : (g * cosB sa ca x) ^ 2 = g ^ 2 * (1 - (ca * sin x) ^ 2) := by rw [mul_pow]; linear_combination g ^ 2 * one
      rw [this]
      have b1 : (ca * sin x) ^ 2 ≤ 1 := by linarith
      nlinarith [mul_nonneg s1 (show 0 ≤ g - 99 / 100 by linarith), mul_nonneg (show 0 ≤ 1 - (ca * sin x) ^ 2 by linarith)
          (show 0 ≤ g - 99 / 100 by linarith),
        mul_nonneg (mul_nonneg (show 0 ≤ 1 - (ca * sin x) ^ 2 by linarith) (show 0 ≤ g - 99 / 100 by linarith)) (show 0 ≤ g by linarith)]
    calc g * |ca * cos x| ≤ (102 / 100 * ((g * cosB sa ca x) ^ 2 + (ca * sin x) ^ 2)) * cosB sa ca x := mul_le_mul h3 h1 (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have key := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (d u).hasDerivWithinAt) (fun u _ => b u) (Set.mem_univ t) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs] using key

/-- The longitude in radians that the series of the program give from the arc `t0` to the arc `t`. -/
noncomputable def lonT (f e nn sa ca t0 t : ℝ) : ℝ := lonSphere sa ca t0 t - f * sa * (seriesLon e nn t - seriesLon e nn t0)

theorem z6_lon_near {f e nn ep sa ca : ℝ} (N : Numbers (1 - f) ep sa ca) (hf : |f| ≤ 1 / 100) (he : |e| ≤ 1 / 100) (hn : |nn| ≤ 1 / 100) (t0 t u : ℝ)
    (near : |u - t| ≤ cosB sa ca t / 100) :
    |lonT f e nn sa ca t0 u - lonT f e nn sa ca t0 t| ≤ 103 / 100 / cosB sa ca t * |u - t| := by
  obtain ⟨c0, c2⟩ := N.x3_cosB t
  have sa1 : |sa| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [N.one, sq_nonneg ca]) one_pos.le
  have c1 : cosB sa ca t ≤ 1 := by
    have := N.one
    have q : ca ^ 2 * cos t ^ 2 ≤ ca ^ 2 * 1 := mul_le_mul_of_nonneg_left (cos_sq_le_one t) (sq_nonneg ca)
    exact (sq_le_one_iff₀ c0.le).mp (by rw [c2, mul_pow]; linarith)
  have d (x : ℝ) : HasDerivAt (lonT f e nn sa ca t0) (sa / cosB sa ca x ^ 2 - f * sa * ev e (cos (2 * x)) nn lonP) x :=
    ((N.x3_sphere_cont.integral_hasStrictDerivAt t0 x).hasDerivAt).fun_sub (((x3_s_lon_slope e nn x).sub_const _).const_mul (f * sa))
  have b (x : ℝ) (hx : x ∈ Set.uIcc t u) : ‖sa / cosB sa ca x ^ 2 - f * sa * ev e (cos (2 * x)) nn lonP‖ ≤ 103 / 100 / cosB sa ca t := by
    obtain ⟨d0, d2⟩ := N.x3_cosB x
    have close : |x - t| ≤ |u - t| := Set.abs_sub_left_of_mem_uIcc hx
    have low := z6_cosB_low N t x
    have h2 := x3_p_small he hn le_rfl (abs_cos_le_one (2 * x)) 0 _ _ x3_p_lon.2.2.2.1
    push_cast at h2
    have i1 : |sa / cosB sa ca x ^ 2| ≤ 1 / (99 / 100 * cosB sa ca t) := by
      have h1 : |sa| ≤ cosB sa ca x := abs_le_of_sq_le_sq (by rw [d2]; linarith [sq_nonneg (ca * cos x)]) d0.le
      rw [abs_div, abs_of_pos (pow_pos d0 2), div_le_div_iff₀ (pow_pos d0 2) (by positivity), one_mul]
      have h3 : 99 / 100 * cosB sa ca t ≤ cosB sa ca x := by linarith
      calc |sa| * (99 / 100 * cosB sa ca t) ≤ cosB sa ca x * cosB sa ca x := mul_le_mul h1 h3 (by positivity) d0.le
        _ = _ := by ring
    have i2 : |f * sa * ev e (cos (2 * x)) nn lonP| ≤ 102 / 10000 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (1 / 100 * 1) * (102 / 100) := mul_le_mul (mul_le_mul hf sa1 (abs_nonneg _) (by norm_num)) (by simpa using h2) (abs_nonneg _)
              (by norm_num)
        _ = _ := by norm_num
    rw [Real.norm_eq_abs]
    refine ((abs_sub _ _).trans (add_le_add i1 i2)).trans ?_
    have e1 : 1 / (99 / 100 * cosB sa ca t) = 100 / 99 / cosB sa ca t := by field_simp
    have e2 : (102 / 10000 : ℝ) ≤ 102 / 10000 / cosB sa ca t := by rw [le_div_iff₀ c0]; nlinarith
    rw [e1]
    refine (add_le_add le_rfl e2).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) c0.le
  have key := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun x _ => (d x).hasDerivWithinAt) b Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Real.norm_eq_abs] using key

/-- An arc of geodesic between two places given by the sine and the cosine of their reduced latitudes, with the sine and the cosine of the azimuth at
each of them: `s` is its length in polar half-axes by the series of the program, and `L` its difference of longitude in radians, by whole turns. -/
def Link (f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L : ℝ) : Prop :=
  ∃ sa ca t1 t2 : ℝ, 0 < ca ∧ sa ≠ 0 ∧ sa ^ 2 + ca ^ 2 = 1 ∧ sa = sa1 * cb1 ∧ sa = sa2 * cb2 ∧ sb1 = ca * sin t1 ∧ sb2 = ca * sin t2 ∧
    cb1 * ca1 = ca * cos t1 ∧ cb2 * ca2 = ca * cos t2 ∧
    s = seriesLength (third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) t2 - seriesLength (third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) t1 ∧
    ∃ k : ℤ, lonT f (third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) (f / (2 - f)) sa ca t1 t2 = L + 2 * π * k

theorem z6_series_turn (C : ℕ → ℝ) (t : ℝ) : series C (t + π) = series C t ∧ series C (π - t) = -series C t ∧
    series5 C (t + π) = series5 C t ∧ series5 C (π - t) = -series5 C t := by
  have a (l : ℕ) : sin (((l + 1 : ℕ) : ℝ) * (2 * (t + π))) = sin (((l + 1 : ℕ) : ℝ) * (2 * t)) := by
    rw [show ((l + 1 : ℕ) : ℝ) * (2 * (t + π)) = ((l + 1 : ℕ) : ℝ) * (2 * t) + ((l + 1 : ℕ) : ℝ) * (2 * π) by ring, sin_add_nat_mul_two_pi]
  have b (l : ℕ) : sin (((l + 1 : ℕ) : ℝ) * (2 * (π - t))) = -sin (((l + 1 : ℕ) : ℝ) * (2 * t)) := by
    rw [show ((l + 1 : ℕ) : ℝ) * (2 * (π - t)) = ((l + 1 : ℕ) : ℝ) * (2 * π) - ((l + 1 : ℕ) : ℝ) * (2 * t) by ring, sin_nat_mul_two_pi_sub]
  unfold series series5
  simp only [a, b, mul_neg, Finset.sum_neg_distrib, and_self]

theorem z6_length_turn (e t t' : ℝ) : seriesLength e (t' + π) - seriesLength e (t + π) = seriesLength e t' - seriesLength e t ∧
    seriesLength e (π - t) - seriesLength e (π - t') = seriesLength e t' - seriesLength e t := by
  unfold seriesLength
  obtain ⟨a, b, -, -⟩ := z6_series_turn (C1 e) t
  obtain ⟨c, d, -, -⟩ := z6_series_turn (C1 e) t'
  rw [a, b, c, d]
  constructor <;> ring

theorem z6_lon_turn (e n t t' : ℝ) : seriesLon e n (t' + π) - seriesLon e n (t + π) = seriesLon e n t' - seriesLon e n t ∧
    seriesLon e n (π - t) - seriesLon e n (π - t') = seriesLon e n t' - seriesLon e n t := by
  unfold seriesLon
  obtain ⟨-, -, a, b⟩ := z6_series_turn (C3 e n) t
  obtain ⟨-, -, c, d⟩ := z6_series_turn (C3 e n) t'
  rw [a, b, c, d]
  constructor <;> ring

theorem z6_sphere_turn (sa ca t t' : ℝ) : lonSphere sa ca (t + π) (t' + π) = lonSphere sa ca t t' ∧
    lonSphere sa ca (π - t') (π - t) = lonSphere sa ca t t' ∧ lonSphere (-sa) ca t t' = -lonSphere sa ca t t' := by
  have a (u : ℝ) : cosB sa ca (u + π) = cosB sa ca u ∧ cosB sa ca (π - u) = cosB sa ca u ∧ cosB (-sa) ca u = cosB sa ca u := by
    unfold cosB
    rw [cos_add_pi, cos_pi_sub]
    refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> ring
  unfold lonSphere
  refine ⟨?_, ?_, ?_⟩
  · rw [← intervalIntegral.integral_comp_add_right (fun u => sa / cosB sa ca u ^ 2) π]
    simp only [(a _).1]
  · rw [← intervalIntegral.integral_comp_sub_left (fun u => sa / cosB sa ca u ^ 2) π]
    simp only [(a _).2.1]
  · rw [← intervalIntegral.integral_neg]
    simp only [(a _).2.2, neg_div]

/-- The arc travelled the other way. -/
theorem Link.back {f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L : ℝ} (h : Link f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L) :
    Link f sb2 cb2 sa2 (-ca2) sb1 cb1 sa1 (-ca1) s L := by
  obtain ⟨sa, ca, t1, t2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, k, h11⟩ := h
  refine ⟨sa, ca, π - t2, π - t1, h1, h2, h3, h5, h4, by rw [sin_pi_sub]; exact h7, by rw [sin_pi_sub]; exact h6,
    by rw [cos_pi_sub]; linarith, by rw [cos_pi_sub]; linarith, by rw [(z6_length_turn _ t1 t2).2]; exact h10, k, ?_⟩
  rw [← h11]
  unfold lonT
  rw [(z6_lon_turn _ _ t1 t2).2, (z6_sphere_turn sa ca t1 t2).2.1]

/-- The arc seen in the other hemisphere. -/
theorem Link.south {f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L : ℝ} (h : Link f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L) :
    Link f (-sb1) cb1 sa1 (-ca1) (-sb2) cb2 sa2 (-ca2) s L := by
  obtain ⟨sa, ca, t1, t2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, k, h11⟩ := h
  refine ⟨sa, ca, t1 + π, t2 + π, h1, h2, h3, h4, h5, by rw [sin_add_pi]; linarith, by rw [sin_add_pi]; linarith,
    by rw [cos_add_pi]; linarith, by rw [cos_add_pi]; linarith, by rw [(z6_length_turn _ t1 t2).1]; exact h10, k, ?_⟩
  rw [← h11]
  unfold lonT
  rw [(z6_lon_turn _ _ t1 t2).1, (z6_sphere_turn sa ca t1 t2).1]

/-- The arc seen from east to west. -/
theorem Link.west {f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L : ℝ} (h : Link f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L) :
    Link f sb1 cb1 (-sa1) ca1 sb2 cb2 (-sa2) ca2 s (-L) := by
  obtain ⟨sa, ca, t1, t2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, k, h11⟩ := h
  refine ⟨-sa, ca, t1, t2, h1, neg_ne_zero.mpr h2, by rw [neg_sq]; exact h3, by rw [h4]; ring, by rw [h5]; ring, h6, h7, h8, h9, h10, -k, ?_⟩
  push_cast
  unfold lonT at h11 ⊢
  rw [(z6_sphere_turn sa ca t1 t2).2.2]
  linarith

theorem z6_third_small {f : ℝ} (hf : |f| ≤ 1 / 100) : |f / (2 - f)| ≤ 1 / 100 := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  rw [abs_div, abs_of_pos (show 0 < 2 - f by linarith), div_le_iff₀ (by linarith)]
  linarith

theorem z6_numbers {f sa ca : ℝ} (hf : |f| ≤ 1 / 100) (one : sa ^ 2 + ca ^ 2 = 1) (sa0 : sa ≠ 0) :
    Numbers (1 - f) (f * (2 - f) / (1 - f) ^ 2) sa ca := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  refine ⟨⟨g0, ?_, one⟩, sa0⟩
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- What `direct` computes, before any bound: the arc `t1` of the start is any one with the right sine and cosine, 0 on the equator. -/
theorem z6_direct_exact (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 s sa ca t1 : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (ca0 : 0 ≤ ca) (z0 : ca = 0 → t1 = 0) (sa0 : sa ≠ 0)
    (one : sa ^ 2 + ca ^ 2 = 1) (h1 : sa = sin (azi1 * (π / 180)) * cosReduced (1 - f) lat1) (h2 : sinReduced (1 - f) lat1 = ca * sin t1)
    (h3 : cosReduced (1 - f) lat1 * cos (azi1 * (π / 180)) = ca * cos t1) :
    let e := third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2))
    let τ := t1 + series (C1 e) t1 + s / A1 e
    let u := τ + series (C1p e) τ
    (g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 = atan2dx (ca * sin u) ((1 - f) * cosB sa ca u) ∧
      ∃ k : ℤ, (g.direct lat1 lon1 azi1 (a * (1 - f) * s)).2 * (π / 180) = lon1 * (π / 180) + lonT f e (f / (2 - f)) sa ca t1 u + 2 * π * k := by
  intro e τ u
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have n1 := z6_third_small hf
  have N := z6_numbers hf one sa0
  have h : ¬ (0.01 : ℝ) < |g.f| := by rw [hg.flat]; norm_num at hf ⊢; exact hf
  have hr := x3_l_directly g lat1 lon1 azi1 (a * (1 - f) * s) h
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
  simp only [← hal] at h1 h3 k1 k2 k3 k4 k5 k6
  have a1 := sin_sq_add_cos_sq al
  have b1 := x3_d_reduced_one (lat := lat1) g0.ne'
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have c0 : 0 < cosReduced (1 - f) lat1 := lt_of_lt_of_le t0 hc
  obtain ⟨sb, hsb⟩ : ∃ sb, sb = sinReduced (1 - f) lat1 := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = cosReduced (1 - f) lat1 := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = if ¬ sb = 0 ∨ ¬ cos al = 0 then cb * cos al else 1 := ⟨_, rfl⟩
  rw [← hcb] at c0 b1 h1 h3
  rw [← hsb] at b1 h2
  simp only [← hsb, ← hcb] at k1 k2 k3 k4 k5 k6
  rw [← hcs] at k3 k4 k6
  rw [← h1] at k1
  have hz : sin al ≠ 0 := fun z => sa0 (by rw [h1, z, zero_mul])
  have ca2 : ca ^ 2 = cos al ^ 2 + (sin al * sb) ^ 2 := by
    rw [show ca ^ 2 = 1 - sa ^ 2 by linarith, h1]; linear_combination -(sin al ^ 2) * b1 - a1
  have hca : L.calp0 = ca := by rw [k2, ← ca2, sqrt_sq ca0]
  rw [hca] at m0
  rw [k1] at k5 m8
  obtain ⟨n1', n2'⟩ := x3_d_node b1 a1 c0 cs hcs
  rw [← ca2, sqrt_sq ca0, ← k3] at n1'
  rw [← ca2, sqrt_sq ca0, ← k4] at n2'
  have sc1 : sin t1 = L.ssig1 ∧ cos t1 = L.csig1 := by
    by_cases z : ca = 0
    · rw [z, zero_mul] at h2 h3
      have cal : cos al = 0 := (mul_eq_zero.mp h3).resolve_left c0.ne'
      have hcs1 : cs = 1 := by rw [hcs, h2, cal]; simp
      rw [k3, k4, z0 z, h2, hcs1]
      simp [norm2]
    · exact ⟨mul_left_cancel₀ z (by rw [n1', h2]), mul_left_cancel₀ z (by rw [n2', h3])⟩
  obtain ⟨st1, ct1⟩ := sc1
  have hk : L.k2 = ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2) := by rw [m0, x3_r_geod_sq', hg.second]
  obtain ⟨kk, small⟩ := x3_t_third hf N.toArc
  have th : L.k2 / (2.0 * (1.0 + Num.sqrt (1.0 + L.k2)) + L.k2) = e := by
    simp only [e, third]; rw [num_sqrt, one_lit, show (2.0 : ℝ) = 2 by norm_num, hk]
  rw [th] at m1 m2 m3 m7 m8
  change |e| ≤ _ at small
  obtain ⟨e0, e1⟩ := abs_le.mp (small.trans n1)
  obtain ⟨q1, q2, q3⟩ := (x3_r_c1f e).resolve_right (by linarith)
  obtain ⟨nn, hnn⟩ : ∃ nn, nn = f / (2 - f) := ⟨_, rfl⟩
  obtain ⟨c00, q4⟩ := x3_r_c3f hg e
  rw [← hnn] at q4 ⊢
  have b11 : L.b11 = series (C1 e) t1 := by rw [m4, ← st1, ← ct1, m2, q1]; exact x3_r_series t1 (C1 e) 0
  have b31 : L.b31 = series5 (C3 e nn) t1 := by rw [m9, ← st1, ← ct1, m7, q4]; exact x3_r_series5 t1 (C3 e nn) c00
  have a3c : L.a3c = -f * sa * A3 e nn := by rw [m8, lf, x3_r_a3f hg, ← hnn]
  have tau1 : L.stau1 = sin (t1 + L.b11) ∧ L.ctau1 = cos (t1 + L.b11) := by
    rw [m5, m6, sin_add, cos_add, st1, ct1]
    exact ⟨rfl, rfl⟩
  have A0 : 0 < A1 e := by linarith [(x3_j_size small n1 t1).2.2.1]
  have pos := hr
  simp only [AtDistance, lonOut] at pos
  have ht : a * (1 - f) * s / (L.b * (1.0 + L.a1m1)) = s / A1 e := by
    rw [lb, one_lit, m1, q3]
    field_simp
  rw [ht, tau1.1, tau1.2, ← sin_add, ← cos_add, m3, q2, x3_r_series _ (C1p e) 0, ← st1, ← ct1, k1, hca] at pos
  obtain ⟨sig, hsig⟩ : ∃ sig, sig = s / A1 e - (-series (C1p e) (t1 + L.b11 + s / A1 e) - L.b11) := ⟨_, rfl⟩
  rw [← hsig, ← sin_add, ← cos_add, m7, q4, x3_r_series5 _ (C3 e nn) c00] at pos
  have hu : t1 + sig = u := by simp only [u, τ]; rw [hsig, b11]; ring
  rw [hu] at pos
  obtain ⟨C0, C2⟩ := N.x3_cosB u
  change cosB sa ca u ≠ 0 → _ = (atan2dx (ca * sin u) (L.f1 * cosB sa ca u), _, _) at pos
  replace pos := pos C0.ne'
  rw [lf1, llon] at pos
  simp only [Prod.mk.injEq] at pos
  refine ⟨pos.1, ?_⟩
  have pos2 := pos.2.1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = L.a3c * (sig + (series5 (C3 e nn) u - L.b31)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Num.atan2 (sa * sin u * L.comg1 - cos u * L.somg1) (cos u * L.comg1 + sa * sin u * L.somg1) := ⟨_, rfl⟩
  rw [← hZ, ← hw] at pos2
  have om : cos w = cos (lonSphere sa ca t1 u) ∧ sin w = sin (lonSphere sa ca t1 u) := by
    rw [hw]
    exact N.x3_j_omega t1 u ca0 hz ca2 hcs n1' n2' (by rw [st1, k3]) (by rw [ct1, k4]) st1 ct1 k5 k6
  obtain ⟨m, hm⟩ : ∃ m : ℤ, w = lonSphere sa ca t1 u + 2 * π * m := by
    have c1 : cos (w - lonSphere sa ca t1 u) = 1 := by rw [cos_sub, om.1, om.2]; linarith [sin_sq_add_cos_sq (lonSphere sa ca t1 u)]
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp c1
    exact ⟨m, by linarith⟩
  obtain ⟨-, j1, y1⟩ := x3_d_ang_normalize_spec (ang_normalize lon1 + ang_normalize ((w + Z) / DEGREE))
  obtain ⟨-, j2, y2⟩ := x3_d_ang_normalize_spec lon1
  obtain ⟨-, j3, y3⟩ := x3_d_ang_normalize_spec ((w + Z) / DEGREE)
  have deg : (DEGREE : ℝ) = π / 180 := by simp only [DEGREE, HD, num_pi, num_div]; norm_num
  have hZ' : Z = -(f * sa * (seriesLon e nn u - seriesLon e nn t1)) := by
    rw [hZ, a3c, b31, show sig = u - t1 by linarith]; unfold seriesLon; ring
  refine ⟨m - (j1 + j2 + j3), ?_⟩
  rw [pos2, y1, y2, y3, deg]
  unfold lonT
  rw [hm, hZ']
  push_cast
  field_simp
  ring

theorem z6_atan2dx_right {y x : ℝ} (hx : 0 < x) : atan2dx y x * (π / 180) = arctan (y / x) := by
  rw [x3_d_atan2dx_eq y x (Or.inl hx.ne'), div_mul_cancel₀ _ (by positivity)]
  have b := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < (⟨x, y⟩ : ℂ).re from hx))
  rw [← arctan_tan (abs_lt.mp b).1 (abs_lt.mp b).2, Complex.tan_arg]

theorem z6_lat_back {g lat sa ca t : ℝ} (g0 : 0 < g) (hl : |lat| ≤ 90) (c0 : 0 < cosReduced g lat) (h1 : sinReduced g lat = ca * sin t)
    (h2 : cosReduced g lat = cosB sa ca t) : lat * (π / 180) = latAt g sa ca t ∧ 0 < cos (lat * (π / 180)) := by
  have hp : (0 : ℝ) < π / 180 := by positivity
  have c : 0 < cos (lat * (π / 180)) := by
    unfold cosReduced at c0
    by_contra z
    exact absurd c0 (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp z) (sqrt_nonneg _)))
  refine ⟨?_, c⟩
  obtain ⟨b1, b2⟩ := abs_le.mp hl
  have i1 : -(π / 2) ≤ lat * (π / 180) := by nlinarith
  have i2 : lat * (π / 180) ≤ π / 2 := by nlinarith
  have j1 : -(π / 2) ≠ lat * (π / 180) := fun z => by rw [← z, cos_neg, cos_pi_div_two] at c; exact lt_irrefl _ c
  have j2 : lat * (π / 180) ≠ π / 2 := fun z => by rw [z, cos_pi_div_two] at c; exact lt_irrefl _ c
  have D : 0 < √(cos (lat * (π / 180)) ^ 2 + (g * sin (lat * (π / 180))) ^ 2) := sqrt_pos.mpr (by positivity)
  unfold latAt
  rw [← h1, ← h2, ← arctan_tan (lt_of_le_of_ne i1 j1) (lt_of_le_of_ne i2 j2), tan_eq_sin_div_cos]
  congr 1
  unfold sinReduced cosReduced
  rw [show ∀ x y : ℝ, g * (x / y) = g * x / y from fun x y => by ring, div_div_div_cancel_right₀ D.ne', mul_div_mul_left _ _ g0.ne']

theorem z6_cos_reduced_low {f lat : ℝ} (hf : |f| ≤ 1 / 100) (c : 0 < cos (lat * (π / 180))) :
    cos (lat * (π / 180)) ≤ 101 / 100 * cosReduced (1 - f) lat := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have D : 0 < √(cos (lat * (π / 180)) ^ 2 + ((1 - f) * sin (lat * (π / 180))) ^ 2) := sqrt_pos.mpr (by positivity)
  have D1 : √(cos (lat * (π / 180)) ^ 2 + ((1 - f) * sin (lat * (π / 180))) ^ 2) ≤ 101 / 100 := by
    refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have := sin_sq_add_cos_sq (lat * (π / 180))
    have q : (1 - f) ^ 2 ≤ (101 / 100) ^ 2 := by gcongr; linarith
    rw [mul_pow]
    nlinarith [sq_nonneg (sin (lat * (π / 180))), sq_nonneg (cos (lat * (π / 180))), mul_le_mul_of_nonneg_right q (sq_nonneg (sin (lat * (π / 180))))]
  unfold cosReduced
  rw [show ∀ x y : ℝ, 101 / 100 * (x / y) = 101 / 100 * x / y from fun x y => by ring, le_div_iff₀ D, mul_comm]
  exact mul_le_mul_of_nonneg_right D1 c.le

/-- `direct` from the first end of a `Link`, in its azimuth, over a length `s` that is the length `s'` of the arc within `δ`, both in polar
half-axes. -/
theorem z6_direct_near (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 lat2 sa2 ca2 s s' δ L : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hl2 : |lat2| ≤ 90) (hc2 : 0 < cosReduced (1 - f) lat2)
    (h : Link f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) (sin (azi1 * (π / 180))) (cos (azi1 * (π / 180)))
      (sinReduced (1 - f) lat2) (cosReduced (1 - f) lat2) sa2 ca2 s' L) (hδ : |s - s'| ≤ δ) :
    |((g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 - lat2) * (π / 180)| ≤ 245 * |f / (2 - f)| ^ 7 + 11 / 10 * δ ∧
      (25000 * |f / (2 - f)| ^ 7 + 110 * δ ≤ cos (lat2 * (π / 180)) → ∃ k : ℤ,
        |(g.direct lat1 lon1 azi1 (a * (1 - f) * s)).2 * (π / 180) - (lon1 * (π / 180) + L + 2 * π * k)| ≤
          (250 * |f / (2 - f)| ^ 7 + 12 / 10 * δ) / cos (lat2 * (π / 180))) := by
  obtain ⟨sa, ca, t1, t2, ca0, sa0, one, e1, e2, e3, e4, e5, e6, hs, k, hk⟩ := h
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have n1 := z6_third_small hf
  have N := z6_numbers hf one sa0
  obtain ⟨d1, j, d2⟩ := z6_direct_exact g a f hg ha hf lat1 lon1 azi1 s sa ca t1 hl hc ca0.le (fun z => absurd z ca0.ne') sa0 one e1 e3 e5
  obtain ⟨-, small⟩ := x3_t_third hf N.toArc
  obtain ⟨e, he⟩ : ∃ e, e = third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) := ⟨_, rfl⟩
  rw [← he] at hs hk d1 d2 small
  have A2 := (x3_j_size small n1 t1).2.2.1
  have A0 : 0 < A1 e := by linarith
  have δ0 := (abs_nonneg _).trans hδ
  have tau : |t1 + series (C1 e) t1 + s / A1 e - (t2 + series (C1 e) t2)| ≤ 100 / 99 * δ := by
    have : t1 + series (C1 e) t1 + s / A1 e - (t2 + series (C1 e) t2) = (s - s') / A1 e := by rw [hs]; unfold seriesLength; field_simp; ring
    rw [this, abs_div, abs_of_pos A0, div_le_iff₀ A0]
    nlinarith
  have back := z6_arc_back small n1 tau
  obtain ⟨u, hu⟩ : ∃ u, u = t1 + series (C1 e) t1 + s / A1 e + series (C1p e) (t1 + series (C1 e) t1 + s / A1 e) := ⟨_, rfl⟩
  rw [← hu] at d1 d2 back
  have n0 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  have b2 := x3_d_reduced_one (lat := lat2) g0.ne'
  obtain ⟨B0, B2⟩ := N.x3_cosB t2
  have cB : cosReduced (1 - f) lat2 = cosB sa ca t2 := by
    refine (pow_left_inj₀ hc2.le B0.le two_ne_zero).mp ?_
    rw [B2, show cosReduced (1 - f) lat2 ^ 2 = 1 - sinReduced (1 - f) lat2 ^ 2 by linarith, e4, ← one]
    linear_combination -(ca ^ 2) * sin_sq_add_cos_sq t2
  obtain ⟨la, c0⟩ := z6_lat_back g0 hl2 hc2 e4 cB
  constructor
  · have r : (atan2dx (ca * sin u) ((1 - f) * cosB sa ca u)) * (π / 180) = latAt (1 - f) sa ca u :=
      z6_atan2dx_right (mul_pos g0 (N.x3_cosB u).1)
    rw [d1, sub_mul, r, la]
    refine (z6_lat_near N (by linarith) (by linarith) t2 u).trans ?_
    linarith
  · intro wide
    have low := z6_cos_reduced_low hf c0
    rw [cB] at low
    refine ⟨j + k, ?_⟩
    rw [d2, show lon1 * (π / 180) + lonT f e (f / (2 - f)) sa ca t1 u + 2 * π * j - (lon1 * (π / 180) + L + 2 * π * ((j + k : ℤ) : ℝ)) =
      lonT f e (f / (2 - f)) sa ca t1 u - lonT f e (f / (2 - f)) sa ca t1 t2 by rw [hk]; push_cast; ring]
    refine (z6_lon_near N hf (small.trans n1) n1 t1 t2 u (by linarith)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ B0 c0]
    have x1 := mul_le_mul back low c0.le (by positivity)
    have x2 : 0 ≤ |f / (2 - f)| ^ 7 * cosB sa ca t2 := by positivity
    have x3 : 0 ≤ δ * cosB sa ca t2 := by positivity
    linarith

/-- **The direct problem goes back along an arc.** From the first end of a `Link`, in its azimuth and over its length, `direct` answers the second
end: the latitude within `245 |n|^7` rad and, when the cosine of that latitude is `25000 |n|^7` or more, the longitude the arc reaches within `250
|n|^7` rad over that cosine, by whole turns (`n = f / (2 - f)`, `|f| ≤ 1/100`; on the Earth `n^7` is `4e-20`). -/
theorem z6_direct_link (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 lat2 sa2 ca2 s L : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hl2 : |lat2| ≤ 90) (hc2 : 0 < cosReduced (1 - f) lat2)
    (h : Link f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) (sin (azi1 * (π / 180))) (cos (azi1 * (π / 180)))
      (sinReduced (1 - f) lat2) (cosReduced (1 - f) lat2) sa2 ca2 s L) :
    |((g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 - lat2) * (π / 180)| ≤ 245 * |f / (2 - f)| ^ 7 ∧
      (25000 * |f / (2 - f)| ^ 7 ≤ cos (lat2 * (π / 180)) → ∃ k : ℤ,
        |(g.direct lat1 lon1 azi1 (a * (1 - f) * s)).2 * (π / 180) - (lon1 * (π / 180) + L + 2 * π * k)| ≤
          250 * |f / (2 - f)| ^ 7 / cos (lat2 * (π / 180))) := by
  have key := z6_direct_near g a f hg ha hf lat1 lon1 azi1 lat2 sa2 ca2 s s 0 L hl hc hl2 hc2 h (by simp)
  simpa only [mul_zero, add_zero] using key

end ProjModel.Z6Geod
