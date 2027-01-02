import ProjProofs.Projections.Z6GeodInverseS

/-! # `geodesic`: two places on the equator, nearly opposite, on an oblate ellipsoid -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_series5_flat (C : ℕ → ℝ) {t : ℝ} (h : sin t = 0) : series5 C t = 0 := by
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h
  unfold series5
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← hk, show ((l + 1 : ℕ) : ℝ) * (2 * ((k : ℝ) * π)) = (((l + 1 : ℕ) * (2 * k) : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi, mul_zero]

/-- What `lambda12` answers for two places on the equator: the azimuth is not due east. -/
theorem z6_equator_value (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (hf : |f| ≤ 1 / 100) (d1 d2 x y lam : ℝ) (slope : Slope)
    (c : Array ℝ) (hc : c.size = 7) (x0 : 0 < x) (ua : x ^ 2 + y ^ 2 = 1) (l0 : 0 ≤ lam) (l1 : lam < π) :
    (0 < y → (g.lambda12 0 1 d1 0 1 d2 x y (sin lam) (cos lam) slope c).1.lam12 = -lam) ∧
      (y < 0 → (g.lambda12 0 1 d1 0 1 d2 x y (sin lam) (cos lam) slope c).1.lam12 =
        π - lam - f * A3 (third (y ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) (f / (2 - f)) * x * π) := by
  have pp := pi_pos
  by_cases y0 : y = 0
  · rw [y0]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨ca, Q, t1, t2, w, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7⟩ :=
    z6_lambda_value g a f hg hf 0 1 0 1 d1 d2 x y lam slope c hc le_rfl (Or.inr y0) one_pos one_pos (by norm_num) (by norm_num)
        (by simp) x0 ua l0 l1.le
  rw [b7, if_neg (fun q => l1.ne q.2)]
  have cy : ca = |y| := by
    rw [← abs_of_pos a1]; exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by rw [a2]; ring)
  have Qy : Q = |y| := by
    rw [← abs_of_nonneg a3]; exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by rw [a4]; linear_combination -ua)
  have s1 : sin t1 = 0 := (mul_eq_zero.mp a6).resolve_left a1.ne'
  have s2 : sin t2 = 0 := (mul_eq_zero.mp a8).resolve_left a1.ne'
  have c2 : cos t2 = 1 := mul_left_cancel₀ a1.ne' (by rw [a9, Qy, cy, mul_one])
  have ang (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ π) : (cos v = 1 → v = 0) ∧ (cos v = -1 → v = π) := by
    constructor <;> intro h
    · exact injOn_cos ⟨h0, h1⟩ ⟨le_rfl, pp.le⟩ (by rw [h, cos_zero])
    · exact injOn_cos ⟨h0, h1⟩ ⟨pp.le, le_rfl⟩ (by rw [h, cos_pi])
  have cs : cos (t2 - t1) = cos t1 := by rw [cos_sub, s1, s2, c2]; ring
  have cw : ca ^ 2 * cos w = y * |y| := by
    rw [Qy] at b5; linear_combination b5
  rw [z6_series5_flat _ s1, z6_series5_flat _ s2, a5, cy, sq_abs]
  constructor <;> intro h
  · rw [cy, abs_of_pos h] at a7 cw
    have k1 : cos t1 = 1 := mul_left_cancel₀ h.ne' (by rw [a7])
    have k2 : cos w = 1 := mul_left_cancel₀ (show y ^ 2 ≠ 0 by positivity) (by rw [cw]; ring)
    rw [(ang w b3 b4).1 k2, (ang _ b1 b2).1 (by rw [cs, k1])]
    ring
  · rw [cy, abs_of_neg h] at a7 cw
    have k1 : cos t1 = -1 := mul_left_cancel₀ h.ne (by linear_combination -a7)
    have k2 : cos w = -1 := mul_left_cancel₀ (show y ^ 2 ≠ 0 from pow_ne_zero 2 h.ne) (by linear_combination cw)
    rw [(ang w b3 b4).2 k2, (ang _ b1 b2).2 (by rw [cs, k1])]
    ring

/-- The third flattening that `lambda12` takes due east on the equator. -/
noncomputable def eastE (f : ℝ) : ℝ := third (tiny ^ 2 * (f * (2 - f) / (1 - f) ^ 2))

set_option maxHeartbeats 1000000 in
/-- What `lambda12` answers due east on the equator: half a turn on the sphere. -/
theorem z6_equator_east (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (hf : |f| ≤ 1 / 100) (d1 d2 lam : ℝ) (slope : Slope)
    (c : Array ℝ) (hc : c.size = 7) (l0 : 0 < lam) (l1 : lam < π) :
    let r := (g.lambda12 0 1 d1 0 1 d2 1 0 (sin lam) (cos lam) slope c).1
    r.lam12 = π - lam - f * A3 (eastE f) (f / (2 - f)) * π ∧ r.eps = eastE f ∧ r.sig12 = 0 - (-π) ∧ r.p1 = ⟨sin (-π), cos (-π), d1⟩ ∧
      r.p2 = ⟨sin 0, cos 0, d2⟩ := by
  obtain ⟨t0, t1⟩ := z6_tiny
  have pp := pi_pos
  obtain ⟨hs, c0, c6, h3⟩ := z6_c3f_seven hg (eastE f) hc
  have l2 : (2.0 : ℝ) = 2 := by norm_num
  have sq' (x : ℝ) : Gen.geodesic.sq x = x * x := by simp [Gen.geodesic.sq]
  have n1 : norm2 (0 : ℝ) (-tiny) = (sin (-π), cos (-π)) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, sin_neg, cos_neg, sin_pi, cos_pi, neg_zero, Prod.mk.injEq]
    rw [show (0 : ℝ) ^ 2 + (-tiny) ^ 2 = tiny ^ 2 by ring, sqrt_sq t0.le]
    exact ⟨by simp, by field_simp⟩
  have n2 : norm2 (0 : ℝ) tiny = (sin 0, cos 0) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, sin_zero, cos_zero, Prod.mk.injEq]
    rw [show (0 : ℝ) ^ 2 + tiny ^ 2 = tiny ^ 2 by ring, sqrt_sq t0.le]
    exact ⟨by simp, by field_simp⟩
  have th : tiny * tiny * (f * (2 - f) / (1 - f) ^ 2) /
      (2 * (1 + √(1 + tiny * tiny * (f * (2 - f) / (1 - f) ^ 2))) + tiny * tiny * (f * (2 - f) / (1 - f) ^ 2)) =
      eastE f := by
    unfold eastE third; rw [show (tiny : ℝ) ^ 2 = tiny * tiny from _root_.sq _]
  have root : √((-tiny) ^ 2 + (1 * 0) ^ 2) = (tiny : ℝ) := by rw [show (-tiny : ℝ) ^ 2 + (1 * 0) ^ 2 = tiny ^ 2 by ring, sqrt_sq t0.le]
  have at1 : Complex.arg ⟨cos (-π) * cos 0 + sin (-π) * sin 0, max 0 (cos (-π) * sin 0 - sin (-π) * cos 0) + 0⟩ = 0 - (-π) := by
    have : (⟨cos (-π) * cos 0 + sin (-π) * sin 0, max 0 (cos (-π) * sin 0 - sin (-π) * cos 0) + 0⟩ : ℂ) = ((-1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [this, Complex.arg_ofReal_of_neg (by norm_num)]; ring
  have at2 : Complex.arg ⟨(-tiny * tiny + 1 * 0 * (1 * 0)) * cos lam + (max 0 (-tiny * (1 * 0) - 1 * 0 * tiny) + 0) * sin lam,
      (max 0 (-tiny * (1 * 0) - 1 * 0 * tiny) + 0) * cos lam - (-tiny * tiny + 1 * 0 * (1 * 0)) * sin lam⟩ = π - lam := by
    have : (⟨(-tiny * tiny + 1 * 0 * (1 * 0)) * cos lam + (max 0 (-tiny * (1 * 0) - 1 * 0 * tiny) + 0) * sin lam,
      (max 0 (-tiny * (1 * 0) - 1 * 0 * tiny) + 0) * cos lam - (-tiny * tiny + 1 * 0 * (1 * 0)) * sin lam⟩ : ℂ) =
        ((tiny ^ 2 : ℝ) : ℂ) * (Complex.cos ((π - lam : ℝ)) + Complex.sin ((π - lam : ℝ)) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_sub, sin_pi_sub, show max 0 (-tiny * (1 * 0) - 1 * 0 * tiny) = (0 : ℝ) by simp]
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
    rw [this]
    exact Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith, by linarith⟩
  intro r
  have hr : r = (g.lambda12 0 1 d1 0 1 d2 1 0 (sin lam) (cos lam) slope c).1 := rfl
  clear_value r
  unfold Geodesic.lambda12 at hr
  simp only [id_run, id_pure, id_bind, num_eq, zero_lit, and_self, ↓reduceIte, num_mul, num_hypot, root, num_div, num_abs, num_neg,
    num_lt, num_add, num_sub, num_sqrt, sq', not_true_eq_false, abs_zero, neg_zero, or_self, abs_neg, abs_of_pos t0, mul_one, n1, n2, num_max,
    num_atan2, at1, at2, one_lit, l2, hg.second, hg.flat, th, h3, x3_r_a3f hg] at hr
  simp only [z6_series5_seven, z6_series5_flat _ sin_zero, z6_series5_flat _ (show sin (-π) = 0 by simp)] at hr
  have : r.lam12 = π - lam + -f * A3 (eastE f) (f / (2 - f)) * (0 - -π + (0 - 0)) ∧ r.eps = eastE f ∧ r.sig12 = 0 - (-π) ∧
      r.p1 = ⟨sin (-π), cos (-π), d1⟩ ∧ r.p2 = ⟨sin 0, cos 0, d2⟩ := by
    rw [hr]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨by rw [this.1]; ring, this.2⟩

/-- The solver keeps its start when it is near enough. -/
theorem z6_rounds_stop (g : Geodesic ℝ) (s1 c1 d1 s2 c2 d2 sl cl sa ca : ℝ) (c : Array ℝ)
    (h : |(g.lambda12 s1 c1 d1 s2 c2 d2 sa ca sl cl Slope.Compute c).1.lam12| < 2 ^ (-52 : ℤ)) :
    |(rounds g s1 c1 d1 s2 c2 d2 sl cl sa ca c).lam.lam12| < 2 ^ (-52 : ℤ) := by
  have tol : (TOL0 : ℝ) = 2 ^ (-52 : ℤ) := rfl
  have it1 : (MAXIT1 (α := ℝ)) = 20 := rfl
  have it2 : (MAXIT2 (α := ℝ)) = 83 := rfl
  unfold rounds
  simp only [id_run, id_pure, id_bind, it1, it2, tol]
  refine while_inv Rs.loopFuel _ _
    (fun S : ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ => S.1 = ca ∧ S.2.1 = sa ∧ S.2.2.1 = c ∧ S.2.2.2.1 = 0 ∧
      S.2.2.2.2.2.2.2.2.1 = false)
    (fun S : ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ => |S.2.2.2.2.2.2.2.2.2.2.lam12| < 2 ^ (-52 : ℤ))
    (fun _ => 0) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp [Rs.loopFuel]) ?_
  rintro i ⟨y, x, b, k, xa, ya, xb, yb, tn, tb, lm⟩ ⟨h1, h2, h3, h4, h5⟩
  simp only at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  refine Or.inl ⟨_, if_pos (Or.inl (Or.inr ?_)), ?_⟩
  · have l1 : (1.0 : ℝ) = 1 := by norm_num
    simp only [Int.reduceLT, ↓reduceIte, num_abs, ge_iff_le, not_le, Bool.false_eq_true, l1, one_mul]
    exact h
  · simp only [Int.reduceLT, ↓reduceIte]
    exact h

/-- The factor of the longitude on the ellipsoid, for two places on the equator, as a function of the cosine of the azimuth. -/
noncomputable def equA (f y : ℝ) : ℝ := A3 (third (y ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) (f / (2 - f))

theorem z6_equA {f : ℝ} (hf : |f| ≤ 1 / 100) {y y' : ℝ} (h : |y| ≤ 1) (h' : |y'| ≤ 1) :
    |equA f y - equA f y'| ≤ 12 / 100 * |y ^ 2 - y' ^ 2| ∧ |equA f y - 1| ≤ 12 / 100 * y ^ 2 := by
  obtain ⟨f1, f2⟩ := abs_le.mp hf
  obtain ⟨M, hM⟩ : ∃ M, M = f * (2 - f) / (1 - f) ^ 2 := ⟨_, rfl⟩
  have M1 : |M| ≤ 3 / 100 := by
    have q : 0 < (1 - f) ^ 2 := pow_pos (by linarith only [f2]) 2
    rw [hM, abs_div, abs_mul, abs_of_pos (show 0 < 2 - f by linarith only [f2]), abs_of_pos q, div_le_iff₀ q]
    have q1 := mul_le_mul hf (show 2 - f ≤ 201 / 100 by linarith only [f1]) (by linarith only [f2]) (by norm_num)
    have q2 : (99 / 100) ^ 2 ≤ (1 - f) ^ 2 := by gcongr; linarith only [f2]
    norm_num at q1 q2 ⊢
    linarith only [q1, q2]
  have n1 : |f / (2 - f)| ≤ 1 / 100 := by
    rw [abs_div, abs_of_pos (show 0 < 2 - f by linarith), div_le_iff₀ (by linarith)]; linarith
  have kk (z : ℝ) (z1 : |z| ≤ 1) : |z ^ 2 * M| ≤ 3 / 100 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) z1)).trans M1
  have small (z : ℝ) (hz : |z| ≤ 3 / 100) : |third z| ≤ 1 / 100 := by
    obtain ⟨z1, z2⟩ := abs_le.mp hz
    have r : 98 / 100 ≤ √(1 + z) := le_sqrt_of_sq_le (by linarith)
    unfold third
    rw [abs_div, abs_of_pos (show 0 < 2 * (1 + √(1 + z)) + z by linarith), div_le_iff₀ (by linarith)]
    linarith
  have step (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |equA f u - equA f v| ≤ 12 / 100 * |u ^ 2 - v ^ 2| := by
    unfold equA
    rw [← hM]
    refine (z6_lon_slow (small _ (kk u hu)) (small _ (kk v hv)) n1 0).1.trans ?_
    have := z6_third_slow (kk u hu) (kk v hv)
    rw [← sub_mul, abs_mul] at this
    have := mul_le_mul_of_nonneg_left M1 (abs_nonneg (u ^ 2 - v ^ 2))
    linarith
  refine ⟨step y y' h h', ?_⟩
  have z : equA f 0 = 1 := by simp [equA, third, A3, a3, ev]
  have := step y 0 h (by norm_num)
  rwa [z, show y ^ 2 - 0 ^ 2 = y ^ 2 by ring, abs_of_nonneg (sq_nonneg y)] at this

set_option maxHeartbeats 2000000 in
/-- **The solver ends near on the equator.** Two places on the equator of an oblate ellipsoid, whose longitudes differ by `lam`, over `π (1 - f)` and
under `π`: from the start of the solver the last residual is under `8 * 2^-52`. -/
theorem z6_equator_rounds (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (f0 : 0 < f) (hf : |f| ≤ 1 / 100) (d1 d2 lam ξ : ℝ)
    (c : Array ℝ) (hc : c.size = 7) (ξ0 : 0 < ξ) (ξ1 : ξ < 1) (hl : π - lam = f * π * ξ) (l0 : 0 < lam) :
    |(rounds g 0 1 d1 0 1 d2 (sin lam) (cos lam) ξ (-√(1 - ξ ^ 2)) c).lam.lam12| < 8 * 2 ^ (-52 : ℤ) := by
  have pp := pi_pos
  obtain ⟨t0, t1⟩ := z6_tiny
  have f1 : f ≤ 1 / 100 := (le_abs_self _).trans hf
  have fp : 0 < f * π := by positivity
  have fp1 : f * π ≤ 0.0315 := by
    have := mul_le_mul f1 pi_lt_d2.le pp.le (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have l1 : lam < π := by have : 0 < f * π * ξ := by positivity
                          linarith
  have p52 : (2.2e-16 : ℝ) < 2 ^ (-52 : ℤ) := by norm_num
  have y2 : 0 < 1 - ξ ^ 2 := by nlinarith only [ξ0, ξ1]
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = √(1 - ξ ^ 2) := ⟨_, rfl⟩
  have yp : 0 < y0 := by rw [hy0]; exact sqrt_pos.mpr y2
  have ys : y0 ^ 2 = 1 - ξ ^ 2 := by rw [hy0]; exact sq_sqrt y2.le
  rw [← hy0]
  have one : ξ ^ 2 + (-y0) ^ 2 = 1 := by rw [neg_sq, ys]; ring
  have size1 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith only [h, sq_nonneg x]
  have down (x y : ℝ) (sl : Slope) (c' : Array ℝ) (x0 : 0 < x) (o : x ^ 2 + y ^ 2 = 1) (hy : y < 0) (h : c'.size = 7) (d1 d2 : ℝ) :
      (g.lambda12 0 1 d1 0 1 d2 x y (sin lam) (cos lam) sl c').1.lam12 = f * π * (ξ - equA f y * x) := by
    rw [(z6_equator_value g a f hg hf d1 d2 x y lam sl c' h x0 o l0.le l1).2 hy, hl]; unfold equA; ring
  by_cases near : ξ * (1 - ξ ^ 2) ≤ 5.8e-14
  · refine (z6_rounds_stop g _ _ _ _ _ _ _ _ _ _ c ?_).trans (by norm_num)
    rw [down ξ (-y0) _ c ξ0 one (by linarith) hc, show f * π * (ξ - equA f (-y0) * ξ) = -(f * π * ξ * (equA f (-y0) - 1)) by ring, abs_neg, abs_mul,
      abs_of_pos (show 0 < f * π * ξ by positivity)]
    have h1 := (z6_equA hf (size1 _ _ one) (size1 _ _ one)).2
    rw [neg_sq, ys] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ f * π * ξ by positivity)
    have h3 := mul_le_mul fp1 near (by positivity) (by norm_num)
    refine lt_of_le_of_lt h2 (lt_of_le_of_lt ?_ p52)
    norm_num at h3 ⊢; linarith only [h3]
  have near' := not_le.mp near
  have ξs : 5.8e-14 < ξ := by nlinarith only [near', ξ0, mul_pos ξ0 (pow_pos ξ0 2)]
  have us : 5.8e-14 < 1 - ξ ^ 2 := lt_of_lt_of_le near' (mul_le_of_le_one_left y2.le ξ1.le)
  have east : ∀ (sl : Slope) (c' : Array ℝ) (h : c'.size = 7) (d1 d2 : ℝ), (g.lambda12 0 1 d1 0 1 d2 1 0 (sin lam) (cos lam) sl c').1.lam12 =
      f * π * (ξ - equA f tiny) := by
    intro sl c' h d1 d2
    rw [(z6_equator_east g a f hg hf d1 d2 lam sl c' h l0 l1).1, hl]; unfold equA eastE; ring
  have alone (x : ℝ) (x0 : 0 < x) (o : x ^ 2 + (0 : ℝ) ^ 2 = 1) : x = 1 := by nlinarith only [x0, o]
  have same (x y : ℝ) (sl : Slope) (c' : Array ℝ) (x0 : 0 < x) (o : x ^ 2 + y ^ 2 = 1) (h : c'.size = 7) :
      (g.lambda12 0 1 d1 0 1 d2 x y (sin lam) (cos lam) sl c').1.lam12 = residual g 0 1 0 1 lam x y := by
    by_cases z : y = 0
    · subst z
      rw [alone x x0 o, east sl c' h]; unfold residual; rw [east _ _ rfl]
    · exact (z6_lambda_link g a f hg hf 0 1 0 1 d1 d2 x y lam sl c' h le_rfl (Or.inr z) one_pos one_pos (by norm_num) (by norm_num)
          (by simp) x0 o).2.1
  have key := z6_rounds_bracket g (residual g 0 1 0 1 lam) 0 1 d1 0 1 d2 (sin lam) (cos lam) ξ (-y0) hc ξ0 one
    fun x y sl c' x0 o h => ⟨z6_lambda_size g a f hg _ _ _ _ _ _ _ _ _ _ sl h, same x y sl c' x0 o h⟩
  have fin := z6_rounds_end g 0 1 d1 0 1 d2 (sin lam) (cos lam) ξ (-y0) hc ξ0 one fun x y sl c' x0 o h =>
      z6_lambda_size g a f hg _ _ _ _ _ _ _ _ _ _ sl h
  obtain ⟨R, hR⟩ : ∃ R, R = rounds g 0 1 d1 0 1 d2 (sin lam) (cos lam) ξ (-y0) c := ⟨_, rfl⟩
  simp only [← hR] at key fin ⊢
  obtain ⟨r1, r2, -⟩ := fin
  obtain ⟨k1, k2⟩ := key
  rcases k2 with k2 | ⟨L, H, -, B⟩
  · exact k2
  have downR (x y : ℝ) (x0 : 0 < x) (o : x ^ 2 + y ^ 2 = 1) (hy : y < 0) : residual g 0 1 0 1 lam x y = f * π * (ξ - equA f y * x) :=
    down x y _ _ x0 o hy rfl 1 1
  have up (x y : ℝ) (x0 : 0 < x) (o : x ^ 2 + y ^ 2 = 1) (hy : 0 ≤ y) : residual g 0 1 0 1 lam x y < 0 := by
    rcases eq_or_lt_of_le hy with z | z
    · subst z
      rw [alone x x0 o]; unfold residual; rw [east _ _ rfl]
      have h1 := (z6_equA hf (y := tiny) (y' := 0) (by rw [abs_of_pos t0]; norm_num at t1 ⊢; linarith) (by norm_num)).2
      have h2 : (tiny : ℝ) ^ 2 ≤ 1e-20 := by
        have : (tiny : ℝ) ^ 2 ≤ (1e-10) ^ 2 := by gcongr; norm_num at t1 ⊢; linarith
        norm_num at this ⊢; exact this
      have h3 := (abs_le.mp h1).1
      have h4 : ξ < 1 - 2.8e-14 := by nlinarith only [us, ξ0]
      refine mul_neg_of_pos_of_neg fp ?_
      norm_num at h2 h4; linarith only [h2, h3, h4]
    · unfold residual
      rw [(z6_equator_value g a f hg hf 1 1 x y lam _ _ rfl x0 o l0.le l1).1 z]; linarith
  have xle (x y : ℝ) (o : x ^ 2 + y ^ 2 = 1) : x ≤ 1 := by nlinarith only [o, sq_nonneg y]
  have highY : R.calp1b ≤ -2e-7 := by
    rcases H with ⟨-, h⟩ | ⟨e1, e2, e3⟩
    · rw [h]; norm_num
    · have n : R.calp1b < 0 := by
        by_contra q
        exact absurd (up _ _ e1 e2 (not_lt.mp q)) (not_lt.mpr e3.le)
      rw [downR _ _ e1 e2 n] at e3
      have h1 := pos_of_mul_pos_right e3 fp.le
      have h2 := (abs_le.mp (z6_equA hf (size1 _ _ e2) (size1 _ _ e2)).2).1
      obtain ⟨Y, hY⟩ : ∃ Y, Y = R.calp1b ^ 2 := ⟨_, rfl⟩
      have Y1 : Y ≤ 1 := by rw [hY]; linarith only [e2, sq_nonneg R.salp1b]
      have Y0 : 0 ≤ Y := by rw [hY]; positivity
      rw [← hY] at h2
      have h3 : (1 - 12 / 100 * Y) * R.salp1b < ξ := by
        have := mul_le_mul_of_nonneg_right (show 1 - 12 / 100 * Y ≤ equA f R.calp1b by linarith) e1.le
        linarith
      have h4 : ((1 - 12 / 100 * Y) * R.salp1b) ^ 2 < ξ ^ 2 := pow_lt_pow_left₀ h3 (mul_nonneg (by linarith) e1.le) two_ne_zero
      rw [mul_pow, show R.salp1b ^ 2 = 1 - Y by rw [hY]; linarith only [e2]] at h4
      have h5 : 1 - 124 / 100 * Y ≤ (1 - 12 / 100 * Y) ^ 2 * (1 - Y) := by
        nlinarith only [mul_nonneg Y0 Y0, mul_nonneg Y0 (sub_nonneg.mpr Y1), mul_nonneg (mul_nonneg Y0 Y0) (sub_nonneg.mpr Y1)]
      have h6 : (2e-7) ^ 2 ≤ (-R.calp1b) ^ 2 := by rw [neg_sq, ← hY]; norm_num at us ⊢; linarith only [us, h4, h5]
      linarith [(abs_le_of_sq_le_sq' h6 (by linarith)).2]
  have lowX : R.calp1a < 0 → ξ < 1.13 * R.salp1a ∧ R.salp1a ^ 2 + R.calp1a ^ 2 = 1 ∧ ξ < equA f R.calp1a * R.salp1a := by
    intro n
    rcases L with ⟨-, h⟩ | ⟨e1, e2, e3⟩
    · rw [h] at n; norm_num at n
    · rw [downR _ _ e1 e2 n] at e3
      have h1 : ξ - equA f R.calp1a * R.salp1a < 0 := by
        by_contra q
        exact absurd e3 (not_lt.mpr (mul_nonneg fp.le (not_lt.mp q)))
      have h2 := (abs_le.mp (z6_equA hf (size1 _ _ e2) (size1 _ _ e2)).2).2
      have h3 : R.calp1a ^ 2 ≤ 1 := by linarith only [e2, sq_nonneg R.salp1a]
      have h4 := mul_le_mul_of_nonneg_right (show equA f R.calp1a ≤ 1.13 by linarith) e1.le
      exact ⟨by linarith, e2, by linarith⟩
  obtain ⟨b1, b2, b3, b4⟩ := B
  have yR : R.calp1 < 0 := by
    have := (abs_le.mp b4).1
    norm_num at this highY; linarith
  have yA : R.calp1a < 0 := by
    have h1 := (abs_le.mp b2).2
    have h2 := (abs_le.mp b4).1
    norm_num at h1 h2 highY; linarith
  obtain ⟨u1, u2, u3⟩ := lowX yA
  rw [k1, downR _ _ r1 r2 yR, abs_mul, abs_of_pos fp]
  have move (x y : ℝ) (x0 : 0 < x) (o : x ^ 2 + y ^ 2 = 1) (h1 : |x - R.salp1| ≤ 2.3e-16) : |equA f y * x - equA f R.calp1 * R.salp1| ≤ 4e-16 := by
    have q1 := (z6_equA hf (size1 _ _ o) (size1 _ _ r2)).1
    have q2 := (z6_equA hf (size1 _ _ r2) (size1 _ _ r2)).2
    have q3 : |y ^ 2 - R.calp1 ^ 2| ≤ 2 * 2.3e-16 := by
      rw [show y ^ 2 - R.calp1 ^ 2 = -((x - R.salp1) * (x + R.salp1)) by linear_combination o - r2, abs_neg, abs_mul, mul_comm]
      refine mul_le_mul ?_ h1 (abs_nonneg _) (by norm_num)
      rw [abs_of_pos (by positivity)]; linarith [xle _ _ o, xle _ _ r2]
    have q4 : |equA f R.calp1| ≤ 1.13 := by
      have : R.calp1 ^ 2 ≤ 1 := by linarith only [r2, sq_nonneg R.salp1]
      have := abs_le.mp q2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show equA f y * x - equA f R.calp1 * R.salp1 = (equA f y - equA f R.calp1) * x + equA f R.calp1 * (x - R.salp1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos x0]
    have w1 := mul_le_mul q1 (xle _ _ o) x0.le (by positivity)
    have w2 := mul_le_mul q4 h1 (abs_nonneg _) (by norm_num)
    norm_num at w2 q3 ⊢; linarith
  have bound : |ξ - equA f R.calp1 * R.salp1| ≤ 4e-16 := by
    rw [abs_le]
    constructor
    · rcases H with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · have h1 := (abs_le.mp b3).1
        rw [e1] at h1
        have h2 := (abs_le.mp (z6_equA hf (size1 _ _ r2) (size1 _ _ r2)).2).2
        have h3 : R.calp1 ^ 2 ≤ 1 := by linarith only [r2, sq_nonneg R.salp1]
        have h4 := mul_le_mul_of_nonneg_right (show equA f R.calp1 ≤ 1.13 by linarith) r1.le
        norm_num at h1 h4 t1 ⊢; linarith
      · have yb : R.calp1b < 0 := by linarith
        rw [downR _ _ e1 e2 yb] at e3
        have v1 := pos_of_mul_pos_right e3 fp.le
        have := (abs_le.mp (move _ _ e1 e2 b3)).1
        linarith
    · have := (abs_le.mp (move _ _ L.isEnd.1 u2 b1)).2
      linarith
  refine lt_of_le_of_lt (mul_le_mul fp1 bound (abs_nonneg _) (by norm_num)) (by norm_num)

end ProjModel.Z6Geod
