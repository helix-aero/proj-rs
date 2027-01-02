import ProjProofs.Projections.Z6GeodInverseO

/-! # `geodesic`: how fast the residual of `lambda12` moves with the azimuth -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

set_option maxHeartbeats 2000000 in
/-- **The residual of `lambda12`, written out**: `ca` is the cosine of the azimuth at the equator, `t1` and `t2` are the arcs of the two places, `w`
the difference of longitude on the sphere, `lam` the one asked. -/
theorem z6_lambda_value (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (hf : |f| ≤ 1 / 100) (s1 c1 s2 c2 d1 d2 sa1 ca1 lam : ℝ) (slope : Slope)
    (c : Array ℝ) (hc : c.size = 7) (s10 : s1 ≤ 0) (nz : s1 ≠ 0 ∨ ca1 ≠ 0) (c10 : 0 < c1) (c20 : 0 < c2) (u1 : c1 ^ 2 + s1 ^ 2 = 1)
    (u2 : c2 ^ 2 + s2 ^ 2 = 1) (le : |s2| ≤ -s1) (sa0 : 0 < sa1) (ua : sa1 ^ 2 + ca1 ^ 2 = 1) (l0 : 0 ≤ lam) (l1 : lam ≤ π) :
    ∃ ca Q t1 t2 w e, 0 < ca ∧ ca ^ 2 = ca1 ^ 2 + (sa1 * s1) ^ 2 ∧ 0 ≤ Q ∧ Q ^ 2 = c2 ^ 2 - (sa1 * c1) ^ 2 ∧
      e = third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) ∧ ca * sin t1 = s1 ∧ ca * cos t1 = ca1 * c1 ∧ ca * sin t2 = s2 ∧ ca * cos t2 = Q ∧
      0 ≤ t2 - t1 ∧ t2 - t1 ≤ π ∧ 0 ≤ w ∧ w ≤ π ∧
      ca ^ 2 * c1 * c2 * cos w = ca1 * c1 * Q + sa1 * c1 * s1 * (sa1 * c1 * s2) ∧
      ca ^ 2 * c1 * c2 * sin w = ca1 * c1 * (sa1 * c1 * s2) - sa1 * c1 * s1 * Q ∧
      (g.lambda12 s1 c1 d1 s2 c2 d2 sa1 ca1 (sin lam) (cos lam) slope c).1.lam12 = (if w = 0 ∧ lam = π then π else w - lam) -
        f * A3 e (f / (2 - f)) * (sa1 * c1) * (t2 - t1 + (series5 (C3 e (f / (2 - f))) t2 - series5 (C3 e (f / (2 - f))) t1)) := by
  obtain ⟨sa, hsa⟩ : ∃ sa, sa = sa1 * c1 := ⟨_, rfl⟩
  have sp : 0 < sa := by rw [hsa]; positivity
  obtain ⟨ca, hca⟩ : ∃ ca, ca = √(ca1 ^ 2 + (sa1 * s1) ^ 2) := ⟨_, rfl⟩
  have ca2 : ca ^ 2 = ca1 ^ 2 + (sa1 * s1) ^ 2 := by rw [hca]; exact sq_sqrt (by positivity)
  have ca0 : 0 < ca := by
    rw [hca]; refine sqrt_pos.mpr ?_
    rcases nz with z | z
    · linarith [sq_nonneg ca1, sq_pos_of_ne_zero (mul_ne_zero sa0.ne' z)]
    · linarith [sq_nonneg (sa1 * s1), sq_pos_of_ne_zero z]
  have cz : (s1 = 0 ∧ ca1 = 0) = False := eq_false fun h => nz.elim (fun z => z h.1) fun z => z h.2
  have one : sa ^ 2 + ca ^ 2 = 1 := by rw [hsa, ca2]; linear_combination sa1 ^ 2 * u1 + ua
  have N := z6_numbers hf one sp.ne'
  have s22 : s2 ^ 2 ≤ s1 ^ 2 := by rw [← sq_abs s2, ← neg_sq s1]; exact pow_le_pow_left₀ (abs_nonneg _) le 2
  have cc : c1 ≤ c2 := (pow_le_pow_iff_left₀ c10.le c20.le two_ne_zero).mp (by linarith)
  have n1 : s1 ^ 2 + (ca1 * c1) ^ 2 = ca ^ 2 := by rw [ca2]; linear_combination ca1 ^ 2 * u1 - s1 ^ 2 * ua
  obtain ⟨sa2, hsa2⟩ : ∃ x, x = if ¬ c2 = c1 then sa / c2 else sa1 := ⟨_, rfl⟩
  have i1 : sa = sa2 * c2 := by
    rw [hsa2]; split_ifs with z
    · rw [z]; exact hsa
    · field_simp
  obtain ⟨ca2', hca2⟩ : ∃ x, x = if ¬ c2 = c1 ∨ ¬ |s2| = -s1 then
      √((ca1 * c1) * (ca1 * c1) + (if c1 < -s1 then (c2 - c1) * (c1 + c2) else (s1 - s2) * (s1 + s2))) / c2 else |ca1| := ⟨_, rfl⟩
  have other : (s1 - s2) * (s1 + s2) = (c2 - c1) * (c1 + c2) := by linear_combination u1 - u2
  have pos2 : 0 ≤ (ca1 * c1) * (ca1 * c1) + (c2 - c1) * (c1 + c2) :=
    add_nonneg (mul_self_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have i2 : 0 ≤ ca2' ∧ (ca2' * c2) ^ 2 = c2 ^ 2 - sa ^ 2 := by
    rw [hca2, other, ite_self]
    split_ifs with z
    · refine ⟨by positivity, ?_⟩
      rw [div_mul_cancel₀ _ c20.ne', sq_sqrt pos2, hsa]
      linear_combination c1 ^ 2 * ua
    · rw [not_or, not_not, not_not] at z
      refine ⟨abs_nonneg _, ?_⟩
      rw [mul_pow, sq_abs, hsa, z.1]
      linear_combination c1 ^ 2 * ua
  have n2 : s2 ^ 2 + (ca2' * c2) ^ 2 = ca ^ 2 := by rw [i2.2]; linarith
  have m1 : norm2 s1 (ca1 * c1) = (s1 / ca, ca1 * c1 / ca) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, n1, sqrt_sq ca0.le]
  have m2 : norm2 s2 (ca2' * c2) = (s2 / ca, ca2' * c2 / ca) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, n2, sqrt_sq ca0.le]
  obtain ⟨t1, st1, ct1⟩ := x3_j_unit (y := s1) (x := ca1 * c1) (nz.imp id fun z => mul_ne_zero z c10.ne')
  obtain ⟨t2', st2', ct2'⟩ := x3_j_unit (y := s2) (x := ca2' * c2) (by
    by_contra q
    rw [not_or, not_not, not_not] at q
    rw [q.1, q.2] at n2
    exact (pow_pos ca0 2).ne' (by rw [← n2]; ring))
  rw [m1] at st1 ct1
  rw [m2] at st2' ct2'
  simp only at st1 ct1 st2' ct2'
  have up : 0 ≤ ca1 * c1 / ca * (s2 / ca) - s1 / ca * (ca2' * c2 / ca) := by
    have k0 : 0 ≤ ca2' * c2 := mul_nonneg i2.1 c20.le
    have k1 : |ca1 * c1| ≤ ca2' * c2 := abs_le_of_sq_le_sq (by linarith) k0
    have k2 : |ca1 * c1 * s2| ≤ -s1 * (ca2' * c2) := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul le k1 (abs_nonneg _) (by linarith)
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
    exact div_nonneg (by linarith [(abs_le.mp k2).1]) (by positivity)
  obtain ⟨sig, hsig⟩ : ∃ sig, sig = Complex.arg ⟨ca1 * c1 / ca * (ca2' * c2 / ca) + s1 / ca * (s2 / ca),
    ca1 * c1 / ca * (s2 / ca) - s1 / ca * (ca2' * c2 / ca)⟩ := ⟨_, rfl⟩
  have turn : cos sig = cos (t2' - t1) ∧ sin sig = sin (t2' - t1) := by
    have e1 : ca1 * c1 / ca * (ca2' * c2 / ca) + s1 / ca * (s2 / ca) = cos (t2' - t1) := by rw [cos_sub, st1, ct1, st2', ct2']; ring
    have e2 : ca1 * c1 / ca * (s2 / ca) - s1 / ca * (ca2' * c2 / ca) = sin (t2' - t1) := by rw [sin_sub, st1, ct1, st2', ct2']; ring
    rw [e1, e2] at hsig
    have nz : cos (t2' - t1) ≠ 0 ∨ sin (t2' - t1) ≠ 0 := by
      by_contra q
      rw [not_or, not_not, not_not] at q
      have := sin_sq_add_cos_sq (t2' - t1)
      rw [q.1, q.2] at this; norm_num at this
    obtain ⟨b1, b2⟩ := x3_t_atan _ _ nz
    rw [num_atan2, ← hsig, cos_sq_add_sin_sq, sqrt_one, div_one] at b1 b2
    exact ⟨b1, b2⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = t1 + sig := ⟨_, rfl⟩
  have st2 : sin t2 = s2 / ca := by
    rw [ht2, sin_add, turn.1, turn.2, ← sin_add, add_sub_cancel, st2']
  have ct2 : cos t2 = ca2' * c2 / ca := by
    rw [ht2, cos_add, turn.1, turn.2, ← cos_add, add_sub_cancel, ct2']
  obtain ⟨w, hw⟩ : ∃ w, w = lonSphere sa ca t1 t2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ca ^ 2 * cosB sa ca t2 * cosB sa ca t1 := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; have := (N.x3_cosB t1).1; have := (N.x3_cosB t2).1; positivity
  have om : ca1 * c1 * (ca2' * c2) + sa * s1 * (sa * s2) = m * cos w ∧ ca1 * c1 * (sa * s2) - sa * s1 * (ca2' * c2) = m * sin w := by
    obtain ⟨e1, e2⟩ := N.x3_sphere t1 t2
    obtain ⟨p, -⟩ := N.x3_cosB t2
    obtain ⟨p0, q0⟩ := N.x3_cosB t1
    have q1 : cosB sa ca t1 ^ 2 = cos t1 ^ 2 + sa ^ 2 * sin t1 ^ 2 := by
      rw [q0, mul_pow, show ca ^ 2 = 1 - sa ^ 2 by linarith]
      linear_combination -(sa ^ 2) * sin_sq_add_cos_sq t1
    have x1 : ca1 * c1 = ca * cos t1 := by rw [ct1]; field_simp
    have x2 : s1 = ca * sin t1 := by rw [st1]; field_simp
    have x3 : ca2' * c2 = ca * cos t2 := by rw [ct2]; field_simp
    have x4 : s2 = ca * sin t2 := by rw [st2]; field_simp
    have y1 : cosB sa ca t2 / cosB sa ca t1 = cosB sa ca t2 * cosB sa ca t1 / cosB sa ca t1 ^ 2 := by field_simp
    have o := sin_sq_add_cos_sq w
    rw [← hw, y1] at e1 e2
    rw [x1, x3]
    constructor
    · rw [show sa * s1 * (sa * s2) = ca ^ 2 * (sa * sin t1) * (sa * sin t2) by rw [x2, x4]; ring,
        show ca * cos t1 * (ca * cos t2) = ca ^ 2 * cos t1 * cos t2 by ring, e1, e2, hm]
      have : cosB sa ca t1 ^ 2 ≠ 0 := by positivity
      field_simp
      rw [q1]; ring
    · rw [show ca * cos t1 * (sa * s2) = ca ^ 2 * cos t1 * (sa * sin t2) by rw [x4]; ring,
        show sa * s1 * (ca * cos t2) = ca ^ 2 * (sa * sin t1) * cos t2 by rw [x2]; ring, e1, e2, hm]
      have : cosB sa ca t1 ^ 2 ≠ 0 := by positivity
      field_simp
      rw [q1]; ring
  have somg : 0 ≤ m * sin w := by
    rw [← om.2]
    have : ca1 * c1 * (sa * s2) - sa * s1 * (ca2' * c2) = sa * ca ^ 2 * (ca1 * c1 / ca * (s2 / ca) - s1 / ca * (ca2' * c2 / ca)) := by field_simp
    rw [this]; positivity
  obtain ⟨eta, heta⟩ : ∃ eta, eta = Complex.arg ⟨m * cos w * cos lam + m * sin w * sin lam, m * sin w * cos lam - m * cos w * sin lam⟩ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, w = lam + eta + 2 * π * k := by
    have e : (⟨m * cos w * cos lam + m * sin w * sin lam, m * sin w * cos lam - m * cos w * sin lam⟩ : ℂ) = ⟨m * cos (w - lam), m * sin (w - lam)⟩ :=
        by
      apply Complex.ext <;> simp only [cos_sub, sin_sub] <;> ring
    have nz : m * cos (w - lam) ≠ 0 ∨ m * sin (w - lam) ≠ 0 := by
      by_contra q
      rw [not_or, not_not, not_not] at q
      have a1 := (mul_eq_zero.mp q.1).resolve_left m0.ne'
      have a2 := (mul_eq_zero.mp q.2).resolve_left m0.ne'
      have := sin_sq_add_cos_sq (w - lam)
      rw [a1, a2] at this; norm_num at this
    obtain ⟨b1, b2⟩ := x3_t_atan _ _ nz
    have root : √((m * cos (w - lam)) ^ 2 + (m * sin (w - lam)) ^ 2) = m := by
      rw [show (m * cos (w - lam)) ^ 2 + (m * sin (w - lam)) ^ 2 = m ^ 2 by linear_combination m ^ 2 * sin_sq_add_cos_sq (w - lam), sqrt_sq m0.le]
    rw [num_atan2, ← e, ← heta, root, mul_div_cancel_left₀ _ m0.ne'] at b1 b2
    have c1 : cos (w - lam - eta) = 1 := by rw [cos_sub, b1, b2]; linarith [sin_sq_add_cos_sq (w - lam)]
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp c1
    exact ⟨k, by linarith⟩
  obtain ⟨e, he⟩ : ∃ e, e = third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) := ⟨_, rfl⟩
  have small := (x3_t_third hf N.toArc).2
  rw [← he] at small
  have e1 : 1 - e ≠ 0 := by have := (abs_le.mp (small.trans (z6_third_small hf))).2; intro z; linarith
  have th : ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2) / (2 * (1 + √(1 + ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) + ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2)) =
      e := by
    rw [he]; rfl
  have l2 : (2.0 : ℝ) = 2 := by norm_num
  have sq' (x : ℝ) : Gen.geodesic.sq x = x * x := by simp [Gen.geodesic.sq]
  have cap : √(ca1 ^ 2 + (sa1 * s1) ^ 2) = ca := hca.symm
  have sqc : ca * ca = ca ^ 2 := by ring
  have mx1 : max 0 (ca1 * c1 / ca * (s2 / ca) - s1 / ca * (ca2' * c2 / ca)) = ca1 * c1 / ca * (s2 / ca) - s1 / ca * (ca2' * c2 / ca) :=
      max_eq_right up
  have mx2 : max 0 (m * sin w) = m * sin w := max_eq_right somg
  have form : ∀ (d1 d2 : ℝ) (sl : Slope) (b : Array ℝ), b.size = 7 → ∃ dl, (g.lambda12 s1 c1 d1 s2 c2 d2 sa1 ca1 (sin lam) (cos lam) sl b).1 =
      ({ lam12 := eta + -f * A3 e (f / (2 - f)) * sa * (sig + (series5 (C3 e (f / (2 - f))) t2 - series5 (C3 e (f / (2 - f))) t1)), salp2 := sa2,
          calp2 := ca2',
         sig12 := sig, p1 := ⟨sin t1, cos t1, d1⟩, p2 := ⟨sin t2, cos t2, d2⟩, eps := e,
         domg12 := -f * A3 e (f / (2 - f)) * sa * (sig + (series5 (C3 e (f / (2 - f))) t2 - series5 (C3 e (f / (2 - f))) t1)), dlam12 :=
             dl } : Lambda ℝ) ∧
      (g.lambda12 s1 c1 d1 s2 c2 d2 sa1 ca1 (sin lam) (cos lam) sl b).2.size = 7 := by
    intro d1 d2 sl b hb
    obtain ⟨hs, c0, c6, h3⟩ := z6_c3f_seven hg e hb
    have size (x1 x2 : Sig ℝ) (y : ℝ) (z : ℝ × ℝ) (w : ℤ) := z6_lengths_size g e y x1 x2 z w hs
    refine ⟨(g.lambda12 s1 c1 d1 s2 c2 d2 sa1 ca1 (sin lam) (cos lam) sl b).1.dlam12, ?_, ?_⟩
    · unfold Geodesic.lambda12
      simp only [id_run, id_pure, id_bind, num_eq, zero_lit, cz, ↓reduceIte, num_mul, num_hypot, cap, num_div, num_abs, num_neg,
        num_lt, num_add, num_sub, num_sqrt, sq', ← hsa, ← hsa2, ← hca2, m1, m2, num_max, mx1, add_zero, num_atan2, ← hsig, om.1, om.2, mx2, ← heta,
        one_lit, l2, sqc, hg.second, hg.flat, th, h3, x3_r_a3f hg]
      simp only [← st1, ← ct1, ← st2, ← ct2, z6_series5_seven]
      split_ifs <;> rfl
    · unfold Geodesic.lambda12
      simp only [id_run, id_pure, id_bind, num_eq, zero_lit, cz, ↓reduceIte, num_mul, num_hypot, cap, num_div, num_abs, num_neg,
        num_lt, num_add, num_sub, num_sqrt, sq', one_lit, l2, sqc, hg.second, th, apply_ite Prod.snd, apply_ite Array.size, size, hs, ite_self]
  obtain ⟨dl, r1, r2⟩ := form d1 d2 slope c hc
  have cB1 : ca ^ 2 * cosB sa ca t2 * cosB sa ca t1 = ca ^ 2 * c1 * c2 := by
    have e1 : cosB sa ca t1 = c1 := by
      refine (pow_left_inj₀ (N.x3_cosB t1).1.le c10.le two_ne_zero).mp ?_
      rw [(N.x3_cosB t1).2, show (ca * cos t1) ^ 2 = ca ^ 2 - (ca * sin t1) ^ 2 by linear_combination ca ^ 2 * sin_sq_add_cos_sq t1,
        show ca * sin t1 = s1 by rw [st1]; field_simp]
      linarith
    have e2 : cosB sa ca t2 = c2 := by
      refine (pow_left_inj₀ (N.x3_cosB t2).1.le c20.le two_ne_zero).mp ?_
      rw [(N.x3_cosB t2).2, show (ca * cos t2) ^ 2 = ca ^ 2 - (ca * sin t2) ^ 2 by linear_combination ca ^ 2 * sin_sq_add_cos_sq t2,
        show ca * sin t2 = s2 by rw [st2]; field_simp]
      linarith
    rw [e1, e2]; ring
  obtain ⟨W, hW⟩ : ∃ W, W = Complex.arg ⟨m * cos w, m * sin w⟩ := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; exact Complex.arg_nonneg_iff.mpr somg
  have W1 : W ≤ π := by rw [hW]; exact Complex.arg_le_pi _
  have WT : cos W = cos w ∧ sin W = sin w := by
    have nz' : m * cos w ≠ 0 ∨ m * sin w ≠ 0 := by
      by_contra q
      rw [not_or, not_not, not_not] at q
      have a1 := (mul_eq_zero.mp q.1).resolve_left m0.ne'
      have a2 := (mul_eq_zero.mp q.2).resolve_left m0.ne'
      have := sin_sq_add_cos_sq w
      rw [a1, a2] at this; norm_num at this
    obtain ⟨b1, b2⟩ := x3_t_atan _ _ nz'
    have root : √((m * cos w) ^ 2 + (m * sin w) ^ 2) = m := by
      rw [show (m * cos w) ^ 2 + (m * sin w) ^ 2 = m ^ 2 by linear_combination m ^ 2 * sin_sq_add_cos_sq w, sqrt_sq m0.le]
    rw [num_atan2, ← hW, root, mul_div_cancel_left₀ _ m0.ne'] at b1 b2
    exact ⟨b1, b2⟩
  have sg0 : 0 ≤ sig := by rw [hsig]; exact Complex.arg_nonneg_iff.mpr up
  have sg1 : sig ≤ π := by rw [hsig]; exact Complex.arg_le_pi _
  have gap : t2 - t1 = sig := by rw [ht2]; ring
  have het : eta = if W = 0 ∧ lam = π then π else W - lam := by
    have e0 : (⟨m * cos w * cos lam + m * sin w * sin lam, m * sin w * cos lam - m * cos w * sin lam⟩ : ℂ) =
        m * (Complex.cos ((W - lam : ℝ)) + Complex.sin ((W - lam : ℝ)) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_sub, sin_sub, WT.1, WT.2]
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
    rw [heta]
    split_ifs with q
    · have : (⟨m * cos w * cos lam + m * sin w * sin lam, m * sin w * cos lam - m * cos w * sin lam⟩ : ℂ) = ((-m : ℝ) : ℂ) := by
        rw [← WT.1, ← WT.2, q.1, q.2]
        apply Complex.ext <;> simp
      rw [this]
      exact Complex.arg_ofReal_of_neg (by linarith)
    · rw [e0]
      refine Complex.arg_mul_cos_add_sin_mul_I m0 ⟨?_, by linarith⟩
      rcases eq_or_lt_of_le W0 with z | z
      · have : lam ≠ π := fun h => q ⟨z.symm, h⟩
        have := lt_of_le_of_ne l1 this
        linarith
      · linarith
  refine ⟨ca, ca2' * c2, t1, t2, W, e, ca0, ca2, mul_nonneg i2.1 c20.le, by rw [i2.2, hsa], he, by rw [st1]; field_simp, by rw [ct1]; field_simp,
    by rw [st2]; field_simp, by rw [ct2]; field_simp, by rw [gap]; exact sg0, by rw [gap]; exact sg1, W0, W1, ?_, ?_, ?_⟩
  · rw [WT.1, ← cB1, ← hm, ← om.1, hsa]
  · rw [WT.2, ← cB1, ← hm, ← om.2, hsa]
  · rw [r1, gap]
    simp only
    rw [het, hsa]
    ring

end ProjModel.Z6Geod
