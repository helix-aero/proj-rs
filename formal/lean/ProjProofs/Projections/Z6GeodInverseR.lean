import ProjProofs.Projections.Z6GeodInverseQ

/-! # `geodesic`: the residual of `lambda12` at two near azimuths, and when the solver gives up -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_two_turns {r a1 b1 a2 b2 a1' b1' a2' b2' p q : ℝ} (hr : 0 ≤ r) (h1 : a1 ^ 2 + b1 ^ 2 = r ^ 2) (h2 : a2 ^ 2 + b2 ^ 2 = r ^ 2) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (e1 : (a1 - a1') ^ 2 + (b1 - b1') ^ 2 ≤ p ^ 2) (e2 : (a2 - a2') ^ 2 + (b2 - b2') ^ 2 ≤ q ^ 2) :
    (a1 * a2 + b1 * b2 - (a1' * a2' + b1' * b2')) ^ 2 + (a1 * b2 - b1 * a2 - (a1' * b2' - b1' * a2')) ^ 2 ≤ (r * q + p * r + p * q) ^ 2 := by
  have nn (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  have le (x y t : ℝ) (t0 : 0 ≤ t) (h : x ^ 2 + y ^ 2 ≤ t ^ 2) : ‖(⟨x, y⟩ : ℂ)‖ ≤ t := (abs_le_of_sq_le_sq' (by rw [nn]; exact h) t0).2
  have n1 := le a1 (-b1) r hr (by rw [neg_sq]; exact h1.le)
  have n2 := le a2 b2 r hr h2.le
  have n3 := le (a1 - a1') (-(b1 - b1')) p hp (by rw [neg_sq]; exact e1)
  have n4 := le (a2 - a2') (b2 - b2') q hq e2
  have e : (⟨a1 * a2 + b1 * b2 - (a1' * a2' + b1' * b2'), a1 * b2 - b1 * a2 - (a1' * b2' - b1' * a2')⟩ : ℂ) =
      ⟨a1, -b1⟩ * ⟨a2 - a2', b2 - b2'⟩ + ⟨a1 - a1', -(b1 - b1')⟩ * ⟨a2, b2⟩ - ⟨a1 - a1', -(b1 - b1')⟩ * ⟨a2 - a2', b2 - b2'⟩ := by
    apply Complex.ext <;> simp <;> ring
  rw [← nn, e]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;> rw [norm_mul]
  · exact mul_le_mul n1 n4 (norm_nonneg _) hr
  · exact mul_le_mul n3 n2 (norm_nonneg _) hp
  · exact mul_le_mul n3 n4 (norm_nonneg _) hp

theorem z6_root_apart {Q Q' d : ℝ} (h : 0 ≤ Q) (h' : 0 ≤ Q') (hd : |Q ^ 2 - Q' ^ 2| ≤ d) : (Q - Q') ^ 2 ≤ d := by
  have : (Q - Q') ^ 2 ≤ |Q ^ 2 - Q' ^ 2| := by
    rw [show Q ^ 2 - Q' ^ 2 = (Q - Q') * (Q + Q') by ring, abs_mul, ← sq_abs, _root_.sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (add_nonneg h h')]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact this.trans hd

/-- The arcs and the longitudes on the sphere of two near azimuths. -/
structure Turns (c1 x x' ca ca' t1 t2 w t1' t2' w' h D T : ℝ) : Prop where
  c11 : c1 ≤ 1
  c1a : ca ≤ 1
  c1a' : ca' ≤ 1
  xx : x ≤ 1
  xx' : x' ≤ 1
  D0 : 0 < D
  hD2 : D ^ 2 ≤ 2.2e-8 ^ 2 * ca
  yd : |x ^ 2 - x' ^ 2| ≤ D ^ 2
  v1 : (ca * cos t1 - ca' * cos t1') ^ 2 + (ca * sin t1 - ca' * sin t1') ^ 2 ≤ h ^ 2
  v2 : (ca * cos t2 - ca' * cos t2') ^ 2 + (ca * sin t2 - ca' * sin t2') ^ 2 ≤ D ^ 2
  hT : T = D / ca
  T0 : 0 < T
  DT : D = T * ca
  hT1 : h ≤ T * ca / 89
  sg : |t2 - t1 - (t2' - t1')| ≤ π * (1.012 * T)
  wg : |w - w'| ≤ π * (1.036 * T)
  eqs : ca ^ 2 = 1 - (x * c1) ^ 2 ∧ ca' ^ 2 = 1 - (x' * c1) ^ 2

set_option maxHeartbeats 2000000 in
theorem z6_turns_near {s1 c1 s2 c2 x y x' y' ca Q t1 t2 w ca' Q' t1' t2' w' h : ℝ} (hh : h = 2.4e-16) (far : s1 ≤ -1e-12) (c10 : 0 < c1)
    (c20 : 0 < c2)
    (u1 : c1 ^ 2 + s1 ^ 2 = 1) (u2 : c2 ^ 2 + s2 ^ 2 = 1) (le : |s2| ≤ -s1) (x0 : 0 < x) (x0' : 0 < x') (ua : x ^ 2 + y ^ 2 = 1)
    (ua' : x' ^ 2 + y' ^ 2 = 1) (hx : |x - x'| ≤ h) (hy : |y - y'| ≤ h)
    (a1 : 0 < ca) (a2 : ca ^ 2 = y ^ 2 + (x * s1) ^ 2) (a3 : 0 ≤ Q) (a4 : Q ^ 2 = c2 ^ 2 - (x * c1) ^ 2) (a6 : ca * sin t1 = s1)
    (a7 : ca * cos t1 = y * c1) (a8 : ca * sin t2 = s2) (a9 : ca * cos t2 = Q) (b1 : 0 ≤ t2 - t1) (b2 : t2 - t1 ≤ π) (b3 : 0 ≤ w) (b4 : w ≤ π)
    (b5 : ca ^ 2 * c1 * c2 * cos w = y * c1 * Q + x * c1 * s1 * (x * c1 * s2))
    (b6 : ca ^ 2 * c1 * c2 * sin w = y * c1 * (x * c1 * s2) - x * c1 * s1 * Q)
    (a1' : 0 < ca') (a2' : ca' ^ 2 = y' ^ 2 + (x' * s1) ^ 2) (a3' : 0 ≤ Q') (a4' : Q' ^ 2 = c2 ^ 2 - (x' * c1) ^ 2) (a6' : ca' * sin t1' = s1)
    (a7' : ca' * cos t1' = y' * c1) (a8' : ca' * sin t2' = s2) (a9' : ca' * cos t2' = Q') (b1' : 0 ≤ t2' - t1') (b2' : t2' - t1' ≤ π)
    (b3' : 0 ≤ w') (b4' : w' ≤ π) (b5' : ca' ^ 2 * c1 * c2 * cos w' = y' * c1 * Q' + x' * c1 * s1 * (x' * c1 * s2))
    (b6' : ca' ^ 2 * c1 * c2 * sin w' = y' * c1 * (x' * c1 * s2) - x' * c1 * s1 * Q') : ∃ D T, Turns c1 x x' ca ca' t1 t2 w t1' t2' w' h D T := by
  have pp := pi_pos
  have h0 : 0 < h := by rw [hh]; norm_num
  have c11 : c1 ≤ 1 := by nlinarith only [sq_nonneg s1, u1, c10]
  have c12 : c1 ≤ c2 := by
    refine (abs_le_of_sq_le_sq' ?_ c20.le).2
    have : s2 ^ 2 ≤ s1 ^ 2 := by rw [← sq_abs s2, ← neg_sq s1]; gcongr
    linarith
  have s1a : |s1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg c1]
  have s2a : |s2| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg c2]
  have casz (z z' : ℝ) (o : z ^ 2 + z' ^ 2 = 1) : z' ^ 2 + (z * s1) ^ 2 = 1 - (z * c1) ^ 2 := by linear_combination o + z ^ 2 * u1
  have cs : -s1 ≤ ca := by
    refine (abs_le_of_sq_le_sq' ?_ a1.le).2
    rw [a2, neg_sq, mul_pow, show x ^ 2 = 1 - y ^ 2 by linarith only [ua]]
    nlinarith only [mul_nonneg (sq_nonneg y) (show 0 ≤ 1 - s1 ^ 2 by linarith only [u1, sq_nonneg c1])]
  have yc : |y| ≤ ca := by
    refine (abs_le_of_sq_le_sq' ?_ a1.le).2
    rw [sq_abs, a2]; linarith [sq_nonneg (x * s1)]
  have c1a : ca ≤ 1 := by
    refine (abs_le_of_sq_le_sq' ?_ one_pos.le).2
    rw [a2, casz _ _ ua]; linarith [sq_nonneg (x * c1)]
  have c1a' : ca' ≤ 1 := by
    refine (abs_le_of_sq_le_sq' ?_ one_pos.le).2
    rw [a2', casz _ _ ua']; linarith [sq_nonneg (x' * c1)]
  have cafar : 1e-12 ≤ ca := by linarith
  have xx : x ≤ 1 := by nlinarith only [sq_nonneg y, ua, x0]
  have xx' : x' ≤ 1 := by nlinarith only [sq_nonneg y', ua', x0']
  obtain ⟨D, hD⟩ : ∃ D, D = √(h * (2 * ca + h)) := ⟨_, rfl⟩
  have D2 : D ^ 2 = h * (2 * ca + h) := by rw [hD]; exact sq_sqrt (by positivity)
  have D0 : 0 < D := by rw [hD]; exact sqrt_pos.mpr (by positivity)
  have hD1 : 89 * h ≤ D := by
    refine (abs_le_of_sq_le_sq' ?_ D0.le).2
    rw [D2, mul_pow, _root_.sq h]
    have : 89 ^ 2 * h ≤ 2 * ca + h := by rw [hh]; norm_num at cafar ⊢; linarith
    have := mul_le_mul_of_nonneg_left this h0.le
    linarith only [this]
  have hD2 : D ^ 2 ≤ 2.2e-8 ^ 2 * ca := by
    rw [D2]
    have : 2 * ca + h ≤ 2.0005 * ca := by rw [hh]; norm_num at cafar ⊢; linarith
    refine (mul_le_mul_of_nonneg_left this h0.le).trans ?_
    rw [hh, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) a1.le
  have yd : |x ^ 2 - x' ^ 2| ≤ D ^ 2 := by
    rw [show x ^ 2 - x' ^ 2 = (y' - y) * (y' + y) by linear_combination ua - ua', abs_mul, D2, abs_sub_comm]
    refine mul_le_mul hy ?_ (abs_nonneg _) h0.le
    rw [show y' + y = 2 * y - (y - y') by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have Qd : (Q - Q') ^ 2 ≤ (c1 * D) ^ 2 := by
    refine z6_root_apart a3 a3' ?_
    rw [a4, a4', show c2 ^ 2 - (x * c1) ^ 2 - (c2 ^ 2 - (x' * c1) ^ 2) = c1 ^ 2 * (x' ^ 2 - x ^ 2) by ring, abs_mul, abs_of_nonneg (sq_nonneg c1),
      abs_sub_comm, mul_pow]
    exact mul_le_mul_of_nonneg_left yd (sq_nonneg _)
  have y2 : (y - y') ^ 2 ≤ h ^ 2 := by rw [← sq_abs]; gcongr
  have x2 : (x - x') ^ 2 ≤ h ^ 2 := by rw [← sq_abs]; gcongr
  have v1 : (ca * cos t1 - ca' * cos t1') ^ 2 + (ca * sin t1 - ca' * sin t1') ^ 2 ≤ h ^ 2 := by
    rw [a7, a7', a6, a6', sub_self, show y * c1 - y' * c1 = c1 * (y - y') by ring, mul_pow]
    have := mul_le_mul (pow_le_one₀ (n := 2) c10.le c11) y2 (sq_nonneg _) one_pos.le
    linarith only [this]
  have v2 : (ca * cos t2 - ca' * cos t2') ^ 2 + (ca * sin t2 - ca' * sin t2') ^ 2 ≤ D ^ 2 := by
    rw [a9, a9', a8, a8', sub_self]
    have : (c1 * D) ^ 2 ≤ D ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg D) (pow_le_one₀ c10.le c11)
    linarith
  have sg : |t2 - t1 - (t2' - t1')| ≤ π * ((ca * D + h * ca + h * D) / ca ^ 2) := by
    refine z6_turn_apart (R' := ca' ^ 2) (by positivity) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) (by positivity) ?_ (by positivity)
    have := z6_two_turns (r := ca) a1.le (a1 := ca * cos t1) (b1 := ca * sin t1) (a2 := ca * cos t2) (b2 := ca * sin t2)
      (by linear_combination ca ^ 2 * sin_sq_add_cos_sq t1) (by linear_combination ca ^ 2 * sin_sq_add_cos_sq t2) h0.le D0.le v1 v2
    refine le_trans (le_of_eq ?_) this
    rw [cos_sub, cos_sub, sin_sub, sin_sub]; ring
  have wg : |w - w'| ≤ π * ((ca * (D + h) + 2 * h * ca + 2 * h * (D + h)) / ca ^ 2) := by
    refine z6_turn_apart (R' := ca' ^ 2) (by positivity) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) (by positivity) ?_ (by positivity)
    have sa : ca ^ 2 = 1 - (x * c1) ^ 2 := by rw [a2, casz _ _ ua]
    have n2 : (Q / c2) ^ 2 + (x * c1 * s2 / c2) ^ 2 = ca ^ 2 := by
      rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), a4, sa]; linear_combination (x * c1) ^ 2 * u2
    have cq : (c1 / c2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one c20).mpr c12)
    have := z6_two_turns (r := ca) a1.le (a1 := y) (b1 := x * s1) (a2 := Q / c2) (b2 := x * c1 * s2 / c2) (a1' := y') (b1' := x' * s1)
        (a2' := Q' / c2)
      (b2' := x' * c1 * s2 / c2) a2.symm n2 (show 0 ≤ 2 * h by positivity) (show 0 ≤ D + h by positivity)
      (by
        rw [show x * s1 - x' * s1 = s1 * (x - x') by ring, mul_pow s1]
        have q1 : s1 ^ 2 * (x - x') ^ 2 ≤ 1 * h ^ 2 := mul_le_mul (by linarith [sq_nonneg c1]) x2 (sq_nonneg _) one_pos.le
        linarith [sq_nonneg h])
      (by
        rw [show Q / c2 - Q' / c2 = (Q - Q') / c2 by ring, show x * c1 * s2 / c2 - x' * c1 * s2 / c2 = (c1 / c2) * (s2 * (x - x')) by ring, div_pow,
          mul_pow, mul_pow s2]
        have q1 : (Q - Q') ^ 2 / c2 ^ 2 ≤ D ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          refine Qd.trans ?_
          rw [mul_pow, mul_comm]; gcongr
        have q2 : s2 ^ 2 * (x - x') ^ 2 ≤ h ^ 2 := by
          have := mul_le_mul (show s2 ^ 2 ≤ 1 by linarith [sq_nonneg c2]) x2 (sq_nonneg _) one_pos.le
          linarith
        have q3 : (c1 / c2) ^ 2 * (s2 ^ 2 * (x - x') ^ 2) ≤ h ^ 2 := (mul_le_of_le_one_left (by positivity) cq).trans q2
        have q4 := mul_pos D0 h0
        linarith [show (D + h) ^ 2 = D ^ 2 + 2 * (D * h) + h ^ 2 by ring])
    refine le_trans (le_of_eq ?_) this
    have cc : c1 * c2 ≠ 0 := by positivity
    congr 2
    · have r1 : ca ^ 2 * cos w = y * (Q / c2) + x * s1 * (x * c1 * s2 / c2) := by
        refine mul_left_cancel₀ cc ?_
        rw [show c1 * c2 * (ca ^ 2 * cos w) = ca ^ 2 * c1 * c2 * cos w by ring, b5]; field_simp
      have r2 : ca' ^ 2 * cos w' = y' * (Q' / c2) + x' * s1 * (x' * c1 * s2 / c2) := by
        refine mul_left_cancel₀ cc ?_
        rw [show c1 * c2 * (ca' ^ 2 * cos w') = ca' ^ 2 * c1 * c2 * cos w' by ring, b5']; field_simp
      rw [r1, r2]
    · have r1 : ca ^ 2 * sin w = y * (x * c1 * s2 / c2) - x * s1 * (Q / c2) := by
        refine mul_left_cancel₀ cc ?_
        rw [show c1 * c2 * (ca ^ 2 * sin w) = ca ^ 2 * c1 * c2 * sin w by ring, b6]; field_simp
      have r2 : ca' ^ 2 * sin w' = y' * (x' * c1 * s2 / c2) - x' * s1 * (Q' / c2) := by
        refine mul_left_cancel₀ cc ?_
        rw [show c1 * c2 * (ca' ^ 2 * sin w') = ca' ^ 2 * c1 * c2 * sin w' by ring, b6']; field_simp
      rw [r1, r2]
  obtain ⟨T, hT⟩ : ∃ T, T = D / ca := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have DT : D = T * ca := by rw [hT]; field_simp
  have hT1 : h ≤ T * ca / 89 := by rw [← DT]; linarith
  have hc1 : h ≤ ca / 4000 := by rw [hh]; norm_num at cafar ⊢; linarith
  have sg' : |t2 - t1 - (t2' - t1')| ≤ π * (1.012 * T) := by
    refine sg.trans (mul_le_mul_of_nonneg_left ?_ pp.le)
    rw [div_le_iff₀ (by positivity), DT]
    have q0 := mul_pos T0 (mul_pos a1 a1)
    have q1 := mul_le_mul_of_nonneg_right hT1 a1.le
    have q2 := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ T * ca by positivity)
    norm_num
    linarith only [q0, q1, q2]
  have wg' : |w - w'| ≤ π * (1.036 * T) := by
    refine wg.trans (mul_le_mul_of_nonneg_left ?_ pp.le)
    rw [div_le_iff₀ (by positivity), DT]
    have q0 := mul_pos T0 (mul_pos a1 a1)
    have q1 := mul_le_mul_of_nonneg_right hT1 a1.le
    have q2 := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ T * ca by positivity)
    have q3 := mul_le_mul_of_nonneg_right hc1 h0.le
    norm_num
    linarith only [q0, q1, q2, q3]
  exact ⟨D, T, c11, c1a, c1a', xx, xx', D0, hD2, yd, v1, v2, hT, T0, DT, hT1, sg', wg', ⟨by rw [a2, casz _ _ ua], by rw [a2', casz _ _ ua']⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The residual moves slowly with the azimuth**: two azimuths whose sines and cosines are within `2.4e-16` have residuals within
`7.3e-8 / √|s1|` rad, where `s1`, `1e-12` or more in size, is the sine of the reduced latitude of the place farther from the equator. -/
theorem z6_residual_near (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (hf : |f| ≤ 1 / 100) (s1 c1 s2 c2 d1 d2 x y x' y' lam : ℝ)
    (slope slope' : Slope) (c c' : Array ℝ) (hc : c.size = 7) (hc' : c'.size = 7) (far : s1 ≤ -1e-12) (c10 : 0 < c1) (c20 : 0 < c2)
    (u1 : c1 ^ 2 + s1 ^ 2 = 1) (u2 : c2 ^ 2 + s2 ^ 2 = 1) (le : |s2| ≤ -s1) (x0 : 0 < x) (x0' : 0 < x') (ua : x ^ 2 + y ^ 2 = 1)
    (ua' : x' ^ 2 + y' ^ 2 = 1) (l0 : 0 ≤ lam) (l1 : lam < π) (hx : |x - x'| ≤ 2.4e-16) (hy : |y - y'| ≤ 2.4e-16) :
    |(g.lambda12 s1 c1 d1 s2 c2 d2 x y (sin lam) (cos lam) slope c).1.lam12 -
      (g.lambda12 s1 c1 d1 s2 c2 d2 x' y' (sin lam) (cos lam) slope' c').1.lam12| ≤ 7.3e-8 / √(-s1) := by
  have sn : s1 < 0 := by linarith
  have pp := pi_pos
  obtain ⟨ca, Q, t1, t2, w, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7⟩ :=
    z6_lambda_value g a f hg hf s1 c1 s2 c2 d1 d2 x y lam slope c hc sn.le (Or.inl sn.ne) c10 c20 u1 u2 le x0 ua l0 l1.le
  obtain ⟨ca', Q', t1', t2', w', e', a1', a2', a3', a4', a5', a6', a7', a8', a9', b1', b2', b3', b4', b5', b6', b7'⟩ :=
    z6_lambda_value g a f hg hf s1 c1 s2 c2 d1 d2 x' y' lam slope' c' hc' sn.le (Or.inl sn.ne) c10 c20 u1 u2 le x0' ua' l0 l1.le
  have l2 : ∀ z : ℝ, ¬ (z = 0 ∧ lam = π) := fun z q => l1.ne q.2
  rw [b7, b7', if_neg (l2 _), if_neg (l2 _)]
  clear b7 b7'
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 2.4e-16 := ⟨_, rfl⟩
  rw [← hh] at hx hy
  have h0 : 0 < h := by rw [hh]; norm_num
  obtain ⟨D, T, c11, c1a, c1a', xx, xx', D0, hD2, yd, v1, v2, hT, T0, DT, hT1, sg', wg', ⟨q5, q6⟩⟩ :=
      z6_turns_near hh far c10 c20 u1 u2 le x0 x0' ua ua'
    hx hy a1 a2 a3 a4 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 a1' a2' a3' a4' a6' a7' a8' a9' b1' b2' b3' b4' b5' b6'
  have cs : -s1 ≤ ca := by
    refine (abs_le_of_sq_le_sq' ?_ a1.le).2
    rw [a2, neg_sq, mul_pow, show x ^ 2 = 1 - y ^ 2 by linarith only [ua]]
    nlinarith only [mul_nonneg (sq_nonneg y) (show 0 ≤ 1 - s1 ^ 2 by linarith only [u1, sq_nonneg c1])]
  obtain ⟨n, hn⟩ : ∃ n, n = f / (2 - f) := ⟨_, rfl⟩
  have f0 := abs_nonneg f
  obtain ⟨f1, f2⟩ := abs_le.mp hf
  have n1 : |n| ≤ 1 / 100 := by rw [hn, abs_div, abs_of_pos (show 0 < 2 - f by linarith), div_le_iff₀ (by linarith)]; linarith
  rw [← hn]
  obtain ⟨M, hM⟩ : ∃ M, M = f * (2 - f) / (1 - f) ^ 2 := ⟨_, rfl⟩
  have M1 : |M| ≤ 3 / 100 := by
    have q : 0 < (1 - f) ^ 2 := pow_pos (by linarith only [f2]) 2
    rw [hM, abs_div, abs_mul, abs_of_pos (show 0 < 2 - f by linarith only [f2]), abs_of_pos q, div_le_iff₀ q]
    have q1 := mul_le_mul hf (show 2 - f ≤ 201 / 100 by linarith only [f1]) (by linarith only [f2]) (by norm_num)
    have q2 : (99 / 100) ^ 2 ≤ (1 - f) ^ 2 := by gcongr; linarith only [f2]
    norm_num at q1 q2 ⊢
    linarith only [q1, q2]
  rw [← hM] at a5 a5'
  have kk (z : ℝ) (z0 : 0 < z) (z1 : z ≤ 1) : |z ^ 2 * M| ≤ 3 / 100 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ z0.le z1)).trans M1
  have ee : |e - e'| ≤ 3 / 100 * D ^ 2 := by
    rw [a5, a5']
    refine (z6_third_slow (kk ca a1 c1a) (kk ca' a1' c1a')).trans ?_
    rw [← sub_mul, abs_mul, mul_comm, q5, q6, show 1 - (x * c1) ^ 2 - (1 - (x' * c1) ^ 2) = -(c1 ^ 2 * (x ^ 2 - x' ^ 2)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (sq_nonneg c1)]
    exact mul_le_mul M1 ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ c10.le c11)).trans yd) (by positivity) (by norm_num)
  have small (z : ℝ) (hz : |z| ≤ 3 / 100) : |third z| ≤ 1 / 100 := by
    have := z6_third_slow hz (show |(0 : ℝ)| ≤ 3 / 100 by norm_num)
    have t0 : third 0 = 0 := by simp [third]
    obtain ⟨z1, z2⟩ := abs_le.mp hz
    have r : 98 / 100 ≤ √(1 + z) := le_sqrt_of_sq_le (by linarith)
    unfold third
    rw [abs_div, abs_of_pos (show 0 < 2 * (1 + √(1 + z)) + z by linarith), div_le_iff₀ (by linarith)]
    linarith
  have E := small _ (kk ca a1 c1a)
  have E' := small _ (kk ca' a1' c1a')
  rw [← a5] at E
  rw [← a5'] at E'
  obtain ⟨g1, g2⟩ := z6_lon_coefs E n1
  obtain ⟨g1', g2'⟩ := z6_lon_coefs E' n1
  obtain ⟨g3, -⟩ := z6_lon_slow E E' n1 0
  have g4 := (z6_lon_slow E E' n1 t1').2
  have g5 := (z6_lon_slow E E' n1 t2').2
  have k1 := z6_series5_apart g2 (by norm_num) a1 h0.le v1 a1'.le
  have k2 := z6_series5_apart g2 (by norm_num) a1 D0.le v2 a1'.le
  rw [← hT] at k2
  have k1' : h / ca ≤ T / 89 := by rw [div_le_iff₀ a1]; linarith
  have bnd (t : ℝ) : |series5 (C3 e' n) t| ≤ 1 / 100 := by
    refine le_trans ?_ g2'
    unfold series5
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sin_le_one _).trans ?_) (abs_nonneg _)
    push_cast; have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
  obtain ⟨S, hS⟩ : ∃ S, S = t2 - t1 + (series5 (C3 e n) t2 - series5 (C3 e n) t1) := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = t2' - t1' + (series5 (C3 e' n) t2' - series5 (C3 e' n) t1') := ⟨_, rfl⟩
  have S1 : |S'| ≤ 3.2 := by
    rw [hS']
    have q1 := bnd t1'
    have q2 := bnd t2'
    rw [abs_le] at q1 q2 ⊢
    have := pi_lt_d2
    constructor <;> linarith
  have SS : |S - S'| ≤ π * (1.03 * T) + 0.6 * D ^ 2 := by
    have q1 : |series5 (C3 e n) t2 - series5 (C3 e' n) t2'| ≤ 1 / 100 * (π * T) + 10 * |e - e'| :=
      (abs_sub_le _ (series5 (C3 e n) t2') _).trans (add_le_add k2 g5)
    have q2 : |series5 (C3 e n) t1 - series5 (C3 e' n) t1'| ≤ 1 / 100 * (π * (T / 89)) + 10 * |e - e'| :=
      (abs_sub_le _ (series5 (C3 e n) t1') _).trans (add_le_add (k1.trans (by gcongr)) g4)
    have q3 : S - S' = (t2 - t1 - (t2' - t1')) + (series5 (C3 e n) t2 - series5 (C3 e' n) t2') - (series5 (C3 e n) t1 - series5 (C3 e' n) t1') := by
      rw [hS, hS']; ring
    rw [q3]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add sg' q1)) q2).trans ?_)
    have := mul_pos pp T0
    linarith
  rw [← hS, ← hS']
  obtain ⟨A, hA⟩ : ∃ A, A = A3 e n := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = A3 e' n := ⟨_, rfl⟩
  rw [← hA] at g1 g3 ⊢
  rw [← hA'] at g1' g3 ⊢
  have xc (z : ℝ) (z0 : 0 < z) (z1 : z ≤ 1) : |z * c1| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact mul_le_one₀ z1 c10.le c11
  have P : |A * (x * c1) - A' * (x' * c1)| ≤ 0.12 * D ^ 2 + 1.02 * h := by
    rw [show A * (x * c1) - A' * (x' * c1) = (A - A') * (x * c1) + A' * (c1 * (x - x')) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (xc x x0 xx)).trans ?_
      linarith
    · rw [abs_mul, abs_mul, abs_of_pos c10]
      refine mul_le_mul (by linarith) ((mul_le_of_le_one_left (abs_nonneg _) c11).trans hx) (by positivity) (by norm_num)
  have PS : |A * (x * c1) * S - A' * (x' * c1) * S'| ≤ 1.02 * (π * (1.03 * T) + 0.6 * D ^ 2) + (0.12 * D ^ 2 + 1.02 * h) * 3.2 := by
    rw [show A * (x * c1) * S - A' * (x' * c1) * S' = A * (x * c1) * (S - S') + (A * (x * c1) - A' * (x' * c1)) * S' by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_mul ?_ SS (abs_nonneg _) (by norm_num)
      rw [abs_mul]; refine (mul_le_of_le_one_right (abs_nonneg _) (xc x x0 xx)).trans ?_; linarith
    · rw [abs_mul]; exact mul_le_mul P S1 (abs_nonneg _) (by positivity)
  have D1 : D ≤ 1e-7 := by
    refine (abs_le_of_sq_le_sq' (hD2.trans ?_) (by norm_num)).2
    norm_num; linarith
  have DD : D ^ 2 ≤ 1e-7 * T := by
    rw [_root_.sq]
    have : D ≤ T := by rw [DT]; exact mul_le_of_le_one_right T0.le c1a
    exact mul_le_mul D1 this D0.le (by norm_num)
  have hT2 : h ≤ T / 89 := hT1.trans (by rw [div_le_div_iff_of_pos_right (by norm_num)]; exact mul_le_of_le_one_right T0.le c1a)
  have total : |w - lam - f * A * (x * c1) * S - (w' - lam - f * A' * (x' * c1) * S')| ≤ π * (1.05 * T) := by
    rw [show w - lam - f * A * (x * c1) * S - (w' - lam - f * A' * (x' * c1) * S') =
      (w - w') - f * (A * (x * c1) * S - A' * (x' * c1) * S') by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have q1 := mul_le_mul hf PS (abs_nonneg _) (by norm_num)
    have q2 : 3.14 * T ≤ π * T := mul_le_mul_of_nonneg_right pi_gt_d2.le T0.le
    norm_num at DD q1 wg' q2 ⊢
    linarith
  refine total.trans ?_
  have rt0 : 0 < √(-s1) := sqrt_pos.mpr (by linarith)
  have T1 : T * √(-s1) ≤ 2.2e-8 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, sq_sqrt (by linarith)]
    have q1 : T ^ 2 * ca ≤ 2.2e-8 ^ 2 := by
      rw [hT, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), _root_.sq ca, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD2 a1.le
    exact (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans q1
  rw [le_div_iff₀ rt0]
  calc π * (1.05 * T) * √(-s1) = π * 1.05 * (T * √(-s1)) := by ring
    _ ≤ 3.1416 * 1.05 * 2.2e-8 := mul_le_mul (by linarith [pi_lt_d4]) T1 (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

end ProjModel.Z6Geod
