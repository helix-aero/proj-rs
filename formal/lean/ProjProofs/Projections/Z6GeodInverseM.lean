import ProjProofs.Projections.Z6GeodInverseL

/-! # `geodesic`: the direct problem a hair from a meridian -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_turn_near {w : ℝ} (h : 0 ≤ cos w) : ∃ k : ℤ, |w - 2 * π * k| ≤ π / 2 * |sin w| := by
  have pp := pi_pos
  refine ⟨round (w / (2 * π)), ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = w - 2 * π * (round (w / (2 * π)) : ℤ) := ⟨_, rfl⟩
  have r := abs_sub_round (w / (2 * π))
  have e : v = 2 * π * (w / (2 * π) - (round (w / (2 * π)) : ℤ)) := by rw [hv]; field_simp
  have range : |v| ≤ π := by
    rw [e, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
    nlinarith
  have cv : cos |v| = cos w := by rw [cos_abs, hv, show w - 2 * π * (round (w / (2 * π)) : ℤ) = w - (round (w / (2 * π)) : ℤ) * (2 * π) by
      ring, cos_sub_int_mul_two_pi]
  have sv : sin v = sin w := by rw [hv, show w - 2 * π * (round (w / (2 * π)) : ℤ) = w - (round (w / (2 * π)) : ℤ) * (2 * π) by
      ring, sin_sub_int_mul_two_pi]
  have half : |v| ≤ π / 2 := by
    by_contra z
    have := cos_neg_of_pi_div_two_lt_of_lt (not_le.mp z) (by linarith)
    linarith
  have q : sin |v| = |sin w| := by
    rw [← sv]
    rcases abs_choice v with c | c
    · rw [c, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (abs_eq_self.mp c) (by rw [← c]; exact range))]
    · have : v ≤ 0 := abs_eq_neg_self.mp c
      rw [c, sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le this (by linarith [(abs_le.mp range).1]))]
  have := mul_le_mul_of_nonneg_left (mul_le_sin (abs_nonneg v) half) (show 0 ≤ π / 2 by positivity)
  rw [q, show π / 2 * (2 / π * |v|) = |v| by field_simp] at this
  rw [← hv]; exact this

theorem z6_sphere_cross {g ep sa ca : ℝ} (N : Numbers g ep sa ca) (t1 t : ℝ) :
    cosB sa ca t * cosB sa ca t1 * sin (lonSphere sa ca t1 t) = sa * sin (t - t1) ∧
      cosB sa ca t * cosB sa ca t1 * cos (lonSphere sa ca t1 t) = cos t1 * cos t + sa ^ 2 * (sin t1 * sin t) := by
  obtain ⟨e1, e2⟩ := N.x3_sphere t1 t
  obtain ⟨p0, q0⟩ := N.x3_cosB t1
  have q1 : cosB sa ca t1 ^ 2 = cos t1 ^ 2 + sa ^ 2 * sin t1 ^ 2 := by
    rw [q0, mul_pow, show ca ^ 2 = 1 - sa ^ 2 by linarith [N.one]]
    linear_combination -(sa ^ 2) * sin_sq_add_cos_sq t1
  constructor
  · rw [sin_sub, mul_sub, ← mul_assoc, e2, show sa * (cos t * sin t1) = cos t * (sa * sin t1) by ring, e1]
    field_simp
    rw [q1]; ring
  · rw [show sa ^ 2 * (sin t1 * sin t) = sa * sin t1 * (sa * sin t) by ring, e2, e1]
    field_simp
    rw [q1]; ring

/-- The start of the line of an azimuth near `q`, next to the start of the meridian. -/
theorem z6_hair_start {sb cb sl cl q sa ca η t1 : ℝ} (c0 : 0 < cb) (u1 : cb ^ 2 + sb ^ 2 = 1) (ul : sl ^ 2 + cl ^ 2 = 1) (hsa : sa = sl * cb)
    (one : sa ^ 2 + ca ^ 2 = 1) (ca9 : 99 / 100 ≤ ca) (q1 : q = 1 ∨ q = -1) (way : 0 < q * cl) (hs : |sl| ≤ η) (η1 : η ≤ 1 / 100)
    (h1 : sin t1 = sb) (h2 : cos t1 = cb * q) : ∃ t1', sb = ca * sin t1' ∧ cb * cl = ca * cos t1' ∧ |t1' - t1| ≤ 162 / 100 * η ^ 2 := by
  have qq : q * q = 1 := by rcases q1 with h | h <;> rw [h] <;> norm_num
  have qa : |q| = 1 := by rcases q1 with h | h <;> rw [h] <;> norm_num
  have ca0 : 0 < ca := by linarith
  have ca2 : ca ^ 2 = sb ^ 2 + cb ^ 2 * cl ^ 2 := by rw [show ca ^ 2 = 1 - sa ^ 2 by linarith, hsa]; linear_combination -(cb ^ 2) * ul - u1
  have sb1 : |sb| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg cb]) one_pos.le
  have cb1 : |cb| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg sb]) one_pos.le
  obtain ⟨p, hp⟩ : ∃ p, p = sb * cb * (q - cl) / ca := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (cb ^ 2 * (q * cl) + sb ^ 2) / ca := ⟨_, rfl⟩
  have cc0 : 0 < c := by rw [hc]; positivity
  have pc : p ^ 2 + c ^ 2 = 1 := by
    rw [hp, hc, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_pos ca0 2).ne', ca2]
    linear_combination (sb ^ 2 * cb ^ 2 + cb ^ 4 * cl ^ 2) * qq + (sb ^ 2 + cb ^ 2 * cl ^ 2) * u1
  have p1 : -1 ≤ p ∧ p ≤ 1 := abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg c]) one_pos.le)
  have ce : cos (arcsin p) = c := by rw [cos_arcsin, show 1 - p ^ 2 = c ^ 2 by linarith, sqrt_sq cc0.le]
  have se : sin (arcsin p) = p := sin_arcsin p1.1 p1.2
  refine ⟨t1 + arcsin p, ?_, ?_, ?_⟩
  · rw [sin_add, ce, se, h1, h2, hp, hc, show ∀ A X B Y : ℝ, ca * (A * (X / ca) + B * (Y / ca)) = A * X + B * Y from fun A X B Y => by field_simp]
    linear_combination (-sb) * u1 - (sb * cb ^ 2) * qq
  · rw [cos_add, ce, se, h1, h2, hp, hc, show ∀ A X B Y : ℝ, ca * (A * (X / ca) - B * (Y / ca)) = A * X - B * Y from fun A X B Y => by field_simp]
    linear_combination (-cb * cl) * u1 - (cb ^ 3 * cl) * qq
  · rw [add_sub_cancel_left]
    have dq : |q - cl| ≤ η ^ 2 := by
      have cl1 : q * cl ≤ 1 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, qa, one_mul]
        exact abs_le_of_sq_le_sq (by linarith [sq_nonneg sl]) one_pos.le
      have e : q - cl = q * (1 - q * cl) := by linear_combination cl * qq
      rw [e, abs_mul, qa, one_mul, abs_of_nonneg (by linarith)]
      have h3 : 1 - q * cl ≤ sl ^ 2 := by
        have : (q * cl) ^ 2 = 1 - sl ^ 2 := by linear_combination cl ^ 2 * qq + ul
        nlinarith
      refine h3.trans ?_
      rw [← sq_abs]; gcongr
    have pb : |p| ≤ 100 / 99 * η ^ 2 := by
      rw [hp, abs_div, abs_of_pos ca0, div_le_iff₀ ca0, abs_mul, abs_mul]
      have a1 : |sb| * |cb| * |q - cl| ≤ 1 * 1 * η ^ 2 := by gcongr
      have a2 := mul_le_mul_of_nonneg_left ca9 (show 0 ≤ 100 / 99 * η ^ 2 by positivity)
      linarith
    obtain ⟨A, hA⟩ : ∃ A, A = arcsin p := ⟨_, rfl⟩
    rw [← hA] at ce se ⊢
    have half : |A| ≤ π / 2 := by rw [hA]; exact abs_le.mpr ⟨neg_pi_div_two_le_arcsin p, arcsin_le_pi_div_two p⟩
    obtain ⟨k, hk⟩ := z6_turn_near (w := A) (by rw [ce]; exact cc0.le)
    have q : sin |A| = |sin A| := by
      rcases abs_choice A with w | w
      · rw [w, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (abs_eq_self.mp w) (by rw [← w]; linarith [pi_pos]))]
      · have : A ≤ 0 := abs_eq_neg_self.mp w
        rw [w, sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le this (by linarith [(abs_le.mp half).1, pi_pos]))]
    have := mul_le_mul_of_nonneg_left (mul_le_sin (abs_nonneg A) half) (show 0 ≤ π / 2 by positivity)
    rw [q, se, show π / 2 * (2 / π * |A|) = |A| by field_simp] at this
    have h4 : π / 2 * |p| ≤ 315 / 200 * (100 / 99 * η ^ 2) := mul_le_mul (by linarith [pi_lt_d2]) pb (abs_nonneg _) (by norm_num)
    have : 0 ≤ η ^ 2 := sq_nonneg η
    linarith

/-- The length along the line of an azimuth near the meridian, next to the length along the meridian. -/
theorem z6_hair_length {f sa ca η t1 t1' t2 : ℝ} (hf : |f| ≤ 1 / 100) (one : sa ^ 2 + ca ^ 2 = 1) (sa0 : sa ≠ 0) (hs : |sa| ≤ η) (η1 : η ≤ 1 / 1000)
    (near : |t1' - t1| ≤ 162 / 100 * η ^ 2) (arc : |t2 - t1| ≤ π) :
    |(seriesLength (third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) t2 - seriesLength (third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) t1') -
      (seriesLength (f / (2 - f)) t2 - seriesLength (f / (2 - f)) t1)| ≤ 70 * |f / (2 - f)| ^ 7 + η / 100 := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have small := z6_third_small hf
  obtain ⟨ep, hep⟩ : ∃ ep, ep = f * (2 - f) / (1 - f) ^ 2 := ⟨_, rfl⟩
  have eps := z6_ep_small hf
  have N1 : Arc (1 - f) ep 0 1 := ⟨g0, by rw [hep]; field_simp; ring, by norm_num⟩
  have N : Arc (1 - f) ep sa ca := ⟨g0, N1.ep, one⟩
  rw [← hep] at eps ⊢
  have eps0 := abs_le.mp (eps.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
  obtain ⟨k1, s1⟩ := x3_t_third hf N
  obtain ⟨k2, s2⟩ := x3_t_third hf N1
  have l1 := x3_s_length k1 s1 small t1' t2
  have l2 := x3_s_length k2 s2 small t1 t2
  have e2 : third (1 ^ 2 * ep) = f / (2 - f) := by rw [hep]; exact z6_third_flat hf
  rw [e2] at l2
  have η0 : 0 ≤ η := (abs_nonneg _).trans hs
  have sq0 : sa ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; gcongr
  have ηη : η ^ 2 ≤ η / 1000 := by nlinarith
  have v (c x : ℝ) (c1 : c ^ 2 ≤ 1) : 98 / 100 ≤ √(1 + c ^ 2 * ep * sin x ^ 2) ∧ √(1 + c ^ 2 * ep * sin x ^ 2) ≤ 102 / 100 ∧
      √(1 + c ^ 2 * ep * sin x ^ 2) ^ 2 = 1 + c ^ 2 * ep * sin x ^ 2 := by
    have y0 : 0 ≤ c ^ 2 * sin x ^ 2 := by positivity
    have y1 : c ^ 2 * sin x ^ 2 ≤ 1 := mul_le_one₀ c1 (sq_nonneg _) (sin_sq_le_one x)
    have a1 := mul_nonneg y0 (show 0 ≤ ep + 3 / 100 by linarith [eps0.1])
    have a2 := mul_nonneg y0 (show 0 ≤ 3 / 100 - ep by linarith [eps0.2])
    exact ⟨le_sqrt_of_sq_le (by linarith), sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩, sq_sqrt (by linarith)⟩
  have ca1 : ca ^ 2 ≤ 1 := by linarith [sq_nonneg sa]
  have cont (c : ℝ) : Continuous fun x => √(1 + c ^ 2 * ep * sin x ^ 2) := by fun_prop
  have i1 : |∫ x in t1..t1', √(1 + ca ^ 2 * ep * sin x ^ 2)| ≤ 102 / 100 * (162 / 100 * η ^ 2) := by
    have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := t1) (b := t1') (f := fun x => √(1 + ca ^ 2 * ep * sin x ^ 2))
        (C := 102 / 100)
      (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]; exact (v ca x ca1).2.1)
    exact key.trans (mul_le_mul_of_nonneg_left near (by norm_num))
  have i2 : |∫ x in t1..t2, (√(1 + ca ^ 2 * ep * sin x ^ 2) - √(1 + 1 ^ 2 * ep * sin x ^ 2))| ≤ 2 / 100 * η ^ 2 * π := by
    have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := t1) (b := t2)
      (f := fun x => √(1 + ca ^ 2 * ep * sin x ^ 2) - √(1 + 1 ^ 2 * ep * sin x ^ 2)) (C := 2 / 100 * η ^ 2)
      (fun x _ => by
        obtain ⟨a1, -, a3⟩ := v ca x ca1
        obtain ⟨b1, -, b3⟩ := v 1 x (by norm_num)
        obtain ⟨A, hA⟩ : ∃ A, A = √(1 + ca ^ 2 * ep * sin x ^ 2) := ⟨_, rfl⟩
        obtain ⟨B, hB⟩ : ∃ B, B = √(1 + 1 ^ 2 * ep * sin x ^ 2) := ⟨_, rfl⟩
        rw [← hA] at a1 a3
        rw [← hB] at b1 b3
        rw [Real.norm_eq_abs, ← hA, ← hB]
        have fac : (A - B) * (A + B) = -(ep * (sa ^ 2 * sin x ^ 2)) := by linear_combination a3 - b3 + ep * sin x ^ 2 * one
        have h1 : |A - B| * (A + B) = |ep| * (sa ^ 2 * sin x ^ 2) := by
          rw [← abs_of_pos (show 0 < A + B by linarith), ← abs_mul, fac, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ sa ^ 2 * sin x ^ 2 by positivity)]
        have h2 : |ep| * (sa ^ 2 * sin x ^ 2) ≤ 206 / 10000 * (η ^ 2 * 1) :=
          mul_le_mul (abs_le.mpr ⟨by linarith [eps0.1], by linarith [eps0.2]⟩) (mul_le_mul sq0 (sin_sq_le_one x) (sq_nonneg _) (sq_nonneg _))
              (by positivity) (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left (show 196 / 100 ≤ A + B by linarith) (abs_nonneg (A - B))
        linarith [sq_nonneg η])
    exact key.trans (mul_le_mul_of_nonneg_left arc (by positivity))
  rw [intervalIntegral.integral_sub ((cont ca).intervalIntegrable _ _) ((cont 1).intervalIntegrable _ _)] at i2
  have add := intervalIntegral.integral_add_adjacent_intervals ((cont ca).intervalIntegrable (μ := MeasureTheory.volume) t1 t1')
      ((cont ca).intervalIntegrable t1' t2)
  have far' : |t2 - t1'| ≤ π + 162 / 100 * η ^ 2 := by
    have : t2 - t1' = (t2 - t1) - (t1' - t1) := by ring
    rw [this]; exact (abs_sub _ _).trans (add_le_add arc near)
  have n7 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  have b1 := l1.trans (mul_le_mul_of_nonneg_left far' (by positivity))
  have b2 := l2.trans (mul_le_mul_of_nonneg_left arc (by positivity))
  have p2 := pi_lt_d2
  have pn := mul_le_mul_of_nonneg_left p2.le n7
  have pe := mul_le_mul_of_nonneg_left p2.le (sq_nonneg η)
  have ne := mul_le_mul_of_nonneg_left (show η ^ 2 ≤ 1 / 1000 by linarith) n7
  have h1 := abs_le.mp b1; have h2 := abs_le.mp b2; have h3 := abs_le.mp i1; have h4 := abs_le.mp i2
  norm_num at pn pe
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

set_option maxHeartbeats 1000000 in
/-- `direct` in an azimuth that is north or south but for a sine of at most `η`, over the length of an arc of meridian within `δ`. -/
theorem z6_meridian_hair (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 lat2 q s δ η : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hl2 : |lat2| ≤ 90) (hc2 : 0 < cosReduced (1 - f) lat2)
    (hz : sin (azi1 * (π / 180)) ≠ 0) (hs : |sin (azi1 * (π / 180))| ≤ η) (η1 : η ≤ 1 / 1000) (q1 : q = 1 ∨ q = -1)
        (way : 0 < q * cos (azi1 * (π / 180)))
    (h : Mer f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) q (sinReduced (1 - f) lat2) (cosReduced (1 - f) lat2) 1 s δ)
    (wide : 32000 * |f / (2 - f)| ^ 7 + 200 * δ + 200 * η ≤ cos (lat2 * (π / 180))) :
    |((g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 - lat2) * (π / 180)| ≤ 520 * |f / (2 - f)| ^ 7 + 2 * δ + 2 * η ∧
      ∃ k : ℤ, |(g.direct lat1 lon1 azi1 (a * (1 - f) * s)).2 * (π / 180) - (lon1 * (π / 180) + 2 * π * k)| ≤ 2 * η / cos (lat2 * (π / 180)) := by
  obtain ⟨t1, t2, e1, e2, e3, e4, e5, e6⟩ := h
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have small := z6_third_small hf
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have cb0 : 0 < cosReduced (1 - f) lat1 := lt_of_lt_of_le t0 hc
  have u1 := x3_d_reduced_one (lat := lat1) g0.ne'
  have u2 := x3_d_reduced_one (lat := lat2) g0.ne'
  have ul := sin_sq_add_cos_sq (azi1 * (π / 180))
  have η0 : 0 ≤ η := (abs_nonneg _).trans hs
  have δ0 := (abs_nonneg _).trans e6
  have n0 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  have cb1 : cosReduced (1 - f) lat1 ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (sinReduced (1 - f) lat1)]) one_pos.le).2
  obtain ⟨sa, hsa⟩ : ∃ sa, sa = sin (azi1 * (π / 180)) * cosReduced (1 - f) lat1 := ⟨_, rfl⟩
  have sa0 : sa ≠ 0 := by rw [hsa]; exact mul_ne_zero hz cb0.ne'
  have saη : |sa| ≤ η := by
    rw [hsa, abs_mul, abs_of_pos cb0]
    calc _ ≤ η * 1 := mul_le_mul hs cb1 cb0.le η0
      _ = η := mul_one η
  have sq0 : sa ^ 2 ≤ (1 / 1000) ^ 2 := by rw [← sq_abs]; gcongr; exact saη.trans η1
  obtain ⟨ca, hca⟩ : ∃ ca, ca = √(1 - sa ^ 2) := ⟨_, rfl⟩
  have ca9 : 99 / 100 ≤ ca := by rw [hca]; exact le_sqrt_of_sq_le (by linarith)
  have ca0 : 0 < ca := by linarith
  have one : sa ^ 2 + ca ^ 2 = 1 := by rw [hca, sq_sqrt (by linarith)]; ring
  have N := z6_numbers hf one sa0
  obtain ⟨t1', s1, c1, near⟩ := z6_hair_start cb0 u1 ul hsa one ca9 q1 way hs (by linarith) e1 e2
  have len := z6_hair_length hf one sa0 saη η1 near e5
  obtain ⟨d1, k, d2⟩ := z6_direct_exact g a f hg ha hf lat1 lon1 azi1 s sa ca t1' hl hc ca0.le (fun z => absurd z ca0.ne') sa0 one hsa s1 c1
  obtain ⟨-, smE⟩ := x3_t_third hf N.toArc
  obtain ⟨e, he⟩ : ∃ e, e = third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) := ⟨_, rfl⟩
  rw [← he] at len d1 d2 smE
  have A2 := (x3_j_size smE small t1).2.2.1
  have A0 : 0 < A1 e := by linarith
  have tau : |t1' + series (C1 e) t1' + s / A1 e - (t2 + series (C1 e) t2)| ≤ 100 / 99 * (δ + (70 * |f / (2 - f)| ^ 7 + η / 100)) := by
    have : t1' + series (C1 e) t1' + s / A1 e - (t2 + series (C1 e) t2) = (s - (seriesLength e t2 - seriesLength e t1')) / A1 e := by
      unfold seriesLength; field_simp; ring
    rw [this, abs_div, abs_of_pos A0, div_le_iff₀ A0]
    have b1 := abs_le.mp e6; have b2 := abs_le.mp len
    have : |s - (seriesLength e t2 - seriesLength e t1')| ≤ δ + (70 * |f / (2 - f)| ^ 7 + η / 100) :=
        abs_le.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
    have := mul_le_mul_of_nonneg_left A2 (show 0 ≤ 100 / 99 * (δ + (70 * |f / (2 - f)| ^ 7 + η / 100)) by positivity)
    linarith
  have back := z6_arc_back smE small tau
  obtain ⟨u, hu⟩ : ∃ u, u = t1' + series (C1 e) t1' + s / A1 e + series (C1p e) (t1' + series (C1 e) t1' + s / A1 e) := ⟨_, rfl⟩
  rw [← hu] at back d1 d2
  have c0 : 0 < cos (lat2 * (π / 180)) := by
    have := hc2
    unfold cosReduced at this
    by_contra z
    exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp z) (sqrt_nonneg _)))
  have low := z6_cos_reduced_low hf c0
  rw [mul_one] at e4
  obtain ⟨K, hK⟩ : ∃ K, K = 240 * |f / (2 - f)| ^ 7 + 105 / 100 * (100 / 99 * (δ + (70 * |f / (2 - f)| ^ 7 + η / 100))) := ⟨_, rfl⟩
  rw [← hK] at back
  have K1 : K ≤ cosReduced (1 - f) lat2 / 100 := by rw [hK]; linarith
  obtain ⟨lt, cu⟩ := z6_meridian_lat (g := 1 - f) (by linarith) (by linarith) one ca9 q1 hc2 e4 back K1
  have qq : q * q = 1 := by rcases q1 with h | h <;> rw [h] <;> norm_num
  have cup : 0 < cos u * q := by linarith
  obtain ⟨B0, B2⟩ := N.x3_cosB u
  have B3 : 98 / 100 * cosReduced (1 - f) lat2 ≤ cosB sa ca u := by
    have h1 : ca * (cos u * q) ≤ cosB sa ca u := by
      refine (abs_le_of_sq_le_sq' ?_ B0.le).2
      rw [B2]
      have e : (ca * (cos u * q)) ^ 2 = (ca * cos u) ^ 2 := by linear_combination (ca * cos u) ^ 2 * qq
      rw [e]; linarith [sq_nonneg sa]
    have h2 := mul_le_mul ca9 cu (by positivity) ca0.le
    linarith
  constructor
  · have la : lat2 * (π / 180) = arctan (sin t2 / ((1 - f) * cosReduced (1 - f) lat2)) := by
      have hB : cosReduced (1 - f) lat2 = cosB 0 1 (arcsin (sinReduced (1 - f) lat2)) := by
        unfold cosB
        rw [one_mul, zero_pow two_ne_zero, zero_add, sqrt_sq_eq_abs, cos_arcsin, abs_of_nonneg (sqrt_nonneg _), show 1 - sinReduced
            (1 - f) lat2 ^ 2 = cosReduced (1 - f) lat2 ^ 2 by linarith,
          sqrt_sq hc2.le]
      have sb : -1 ≤ sinReduced (1 - f) lat2 ∧ sinReduced (1 - f) lat2 ≤ 1 := abs_le.mp
          (abs_le_of_sq_le_sq (by linarith [sq_nonneg (cosReduced (1 - f) lat2)]) one_pos.le)
      have := (z6_lat_back (sa := 0) (ca := 1) g0 hl2 hc2 (by rw [sin_arcsin sb.1 sb.2, one_mul]) hB).1
      rw [this]; unfold latAt
      rw [← hB, sin_arcsin sb.1 sb.2, one_mul, e3]
    rw [sub_mul, d1, z6_atan2dx_right (mul_pos g0 B0), la]
    refine lt.trans ?_
    rw [hK]; linarith
  · obtain ⟨x1, x2⟩ := z6_sphere_cross N t1' u
    have cB1 : cosB sa ca t1' = cosReduced (1 - f) lat1 := by
      refine (pow_left_inj₀ (N.x3_cosB t1').1.le cb0.le two_ne_zero).mp ?_
      rw [(N.x3_cosB t1').2, ← c1, hsa]
      linear_combination cosReduced (1 - f) lat1 ^ 2 * ul
    rw [cB1] at x1 x2
    obtain ⟨w, hw⟩ : ∃ w, w = lonSphere sa ca t1' u := ⟨_, rfl⟩
    rw [← hw] at x1 x2
    have BC : 0 < cosB sa ca u * cosReduced (1 - f) lat1 := mul_pos B0 cb0
    have sw : |sin w| ≤ η / cosB sa ca u := by
      rw [le_div_iff₀ B0]
      have : sin w * cosB sa ca u = sin (azi1 * (π / 180)) * sin (u - t1') := by
        refine mul_right_cancel₀ cb0.ne' ?_
        linear_combination x1 + sin (u - t1') * hsa
      rw [← abs_of_pos B0, ← abs_mul, this, abs_mul]
      calc _ ≤ η * 1 := mul_le_mul hs (abs_sin_le_one _) (abs_nonneg _) η0
        _ = η := mul_one η
    have cw : 0 ≤ cos w := by
      have cl : 99 / 100 ≤ q * cos (azi1 * (π / 180)) := by
        refine (abs_le_of_sq_le_sq' ?_ way.le).2
        have h1 : sin (azi1 * (π / 180)) ^ 2 ≤ (1 / 1000) ^ 2 := by rw [← sq_abs]; gcongr; exact hs.trans η1
        have h2 : (q * cos (azi1 * (π / 180))) ^ 2 = cos (azi1 * (π / 180)) ^ 2 := by linear_combination cos (azi1 * (π / 180)) ^ 2 * qq
        rw [h2]; linarith
      have y1 : 9 / 10 * (cosReduced (1 - f) lat1 * cosReduced (1 - f) lat2) ≤ ca * (cos t1' * cos u) := by
        have h1 : ca * (cos t1' * cos u) = cosReduced (1 - f) lat1 * ((q * cos (azi1 * (π / 180))) * (cos u * q)) := by
          rw [← mul_assoc, ← c1]; linear_combination -(cosReduced (1 - f) lat1 * cos (azi1 * (π / 180)) * cos u) * qq
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul cl cu (by positivity) way.le) cb0.le
        rw [h1]
        linarith [mul_pos cb0 hc2]
      have y2 : |sa ^ 2 * (sin t1' * sin u)| ≤ η * (η * cosReduced (1 - f) lat1) := by
        have h1 : |sin t1' * sin u| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)
        have h2 : sa ^ 2 ≤ η * (η * cosReduced (1 - f) lat1) := by
          rw [← sq_abs, pow_two]
          refine mul_le_mul saη ?_ (abs_nonneg _) η0
          rw [hsa, abs_mul, abs_of_pos cb0]
          exact mul_le_mul_of_nonneg_right hs cb0.le
        rw [abs_mul, abs_of_nonneg (sq_nonneg sa)]
        calc _ ≤ sa ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact h2
      have y3 : 9 / 10 * (cosReduced (1 - f) lat1 * cosReduced (1 - f) lat2) ≤ cos t1' * cos u := by
        have ca1 : ca ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg sa]) one_pos.le).2
        have h1 : 0 < ca * (cos t1' * cos u) := lt_of_lt_of_le (by positivity) y1
        have h2 : 0 < cos t1' * cos u := pos_of_mul_pos_right h1 ca0.le
        have := mul_le_mul_of_nonneg_right ca1 h2.le
        linarith
      have y4 : η * (η * cosReduced (1 - f) lat1) ≤ 9 / 10 * (cosReduced (1 - f) lat1 * cosReduced (1 - f) lat2) := by
        have h1 : η ≤ cosReduced (1 - f) lat2 / 100 := by linarith
        have h2 : η * (η * cosReduced (1 - f) lat1) ≤ 1 * (cosReduced (1 - f) lat2 / 100 * cosReduced (1 - f) lat1) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h1 cb0.le) (by positivity) one_pos.le
        linarith [mul_pos cb0 hc2]
      have : 0 ≤ cosB sa ca u * cosReduced (1 - f) lat1 * cos w := by rw [x2]; linarith [(abs_le.mp y2).1]
      exact nonneg_of_mul_nonneg_right this BC
    obtain ⟨m, hm⟩ := z6_turn_near cw
    refine ⟨k + m, ?_⟩
    rw [d2]
    have sl : |seriesLon e (f / (2 - f)) u - seriesLon e (f / (2 - f)) t1'| ≤ 102 / 100 * |u - t1'| := by
      have b (x : ℝ) : ‖ev e (cos (2 * x)) (f / (2 - f)) lonP‖ ≤ 102 / 100 := by
        have h2 := x3_p_small (smE.trans small) small le_rfl (abs_cos_le_one (2 * x)) 0 _ _ x3_p_lon.2.2.2.1
        rw [Real.norm_eq_abs]; push_cast at h2; simpa using h2
      have key := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (x3_s_lon_slope e (f / (2 - f)) x).hasDerivWithinAt) (fun x _ => b x) (Set.mem_univ t1') (Set.mem_univ u)
      simpa only [Real.norm_eq_abs] using key
    have ut : |u - t1'| ≤ 320 / 100 := by
      have : u - t1' = (u - t2) + (t2 - t1) - (t1' - t1) := by ring
      rw [this]
      have h1 := (abs_sub ((u - t2) + (t2 - t1)) (t1' - t1)).trans (add_le_add ((abs_add_le _ _).trans (add_le_add back e5)) near)
      have h2 : η ^ 2 ≤ (1 / 1000) ^ 2 := by gcongr
      have h3 : cosReduced (1 - f) lat2 ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (sinReduced (1 - f) lat2)]) one_pos.le).2
      linarith [pi_lt_d2]
    have fs : |f * sa * (seriesLon e (f / (2 - f)) u - seriesLon e (f / (2 - f)) t1')| ≤ 4 / 100 * η := by
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 / 100 * η * (102 / 100 * (320 / 100)) :=
            mul_le_mul (mul_le_mul hf saη (abs_nonneg _) (by norm_num)) (sl.trans (mul_le_mul_of_nonneg_left ut (by norm_num))) (abs_nonneg _)
                (by positivity)
        _ ≤ _ := by linarith
    have e : lon1 * (π / 180) + lonT f e (f / (2 - f)) sa ca t1' u + 2 * π * k - (lon1 * (π / 180) + 2 * π * ((k + m : ℤ) : ℝ)) =
        (w - 2 * π * m) - f * sa * (seriesLon e (f / (2 - f)) u - seriesLon e (f / (2 - f)) t1') := by
      unfold lonT; rw [← hw]; push_cast; ring
    rw [e]
    refine ((abs_sub _ _).trans (add_le_add hm fs)).trans ?_
    have c2b : 97 / 100 * cos (lat2 * (π / 180)) ≤ cosB sa ca u := by linarith
    have s2 : |sin w| ≤ η / (97 / 100 * cos (lat2 * (π / 180))) := sw.trans (div_le_div_of_nonneg_left η0 (by positivity) c2b)
    have s3 : π / 2 * |sin w| ≤ 315 / 200 * (η / (97 / 100 * cos (lat2 * (π / 180)))) := mul_le_mul (by linarith [pi_lt_d2]) s2 (abs_nonneg _)
        (by norm_num)
    have s4 : 4 / 100 * η ≤ 4 / 100 * η / cos (lat2 * (π / 180)) := by
      rw [le_div_iff₀ c0]
      calc _ ≤ 4 / 100 * η * 1 := mul_le_mul_of_nonneg_left (cos_le_one _) (by positivity)
        _ = _ := mul_one _
    have s5 : 315 / 200 * (η / (97 / 100 * cos (lat2 * (π / 180)))) + 4 / 100 * η / cos (lat2 * (π / 180)) ≤ 2 * η / cos (lat2 * (π / 180)) := by
      rw [show 315 / 200 * (η / (97 / 100 * cos (lat2 * (π / 180)))) = 315 / 194 * η / cos (lat2 * (π / 180)) by ring, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) c0.le
    linarith

end ProjModel.Z6Geod
