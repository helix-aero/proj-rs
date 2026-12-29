import ProjProofs.Core.GeodSeries
import ProjProofs.Core.GeodSphere
import ProjModel.Gen.geodesic.s00

/-! # `geodesic`: the start and the first round of the inverse problem on a sphere, two points off one meridian -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic.MoreG3b

open LotC ProjModel.Gen.geodesic

private theorem z7 : Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := rfl

private theorem c3f_zero (g : Geodesic ℝ) : g.c3f 0 #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by
  have r : Rs.rangeI 1 (N_SERIES (α := ℝ)) = #[1, 2, 3, 4, 5] := by
    apply Array.ext'; simp [N_SERIES, Rs.rangeI, List.range_succ]
  unfold Geodesic.c3f
  rw [r]
  simp [Rs.setIdx, id_bind, ← Array.forIn_toList]

private theorem lengths_keeps (g : Geodesic ℝ) (sig : ℝ) (p1 p2 : Sig ℝ) (cb : ℝ × ℝ) :
    (g.lengths 0 sig p1 p2 cb (WANT_M12B (α := ℝ)) #[0, 0, 0, 0, 0, 0, 0]).2 = #[0, 0, 0, 0, 0, 0, 0] := by
  have w1 : Rs.bitAnd 2 (Rs.bitOr (Rs.bitOr (Rs.bitOr (WANT_M12B (α := ℝ)) (WANT_M0 (α := ℝ))) (WANT_M12 (α := ℝ)))
      (WANT_M21 (α := ℝ))) ≠ 0 := by show Rs.bitAnd 2 (Rs.bitOr (Rs.bitOr (Rs.bitOr 2 4) 8) 16) ≠ 0; decide
  have w2 : ¬ Rs.bitAnd 2 (WANT_S12B (α := ℝ)) ≠ 0 := by show ¬ Rs.bitAnd 2 1 ≠ 0; decide
  have w : (WANT_M12B (α := ℝ)) = 2 := rfl
  have c1 : c1f (0 : ℝ) #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by
    simp only [c1f, id_run, id_pure, fourier_zero]
  rw [w]
  unfold Geodesic.lengths
  simp only [id_run, id_pure, id_bind, w1, w2, decide_true, decide_false, or_true, false_or, Bool.false_eq_true,
    ↓reduceIte, c1, apply_ite Prod.snd, ite_self]

private theorem lengths_arc (g : Geodesic ℝ) (sig : ℝ) (p1 p2 : Sig ℝ) (cb : ℝ × ℝ) :
    (g.lengths 0 sig p1 p2 cb 3 #[0, 0, 0, 0, 0, 0, 0]).1.s12b = sig := by
  have w1 : Rs.bitAnd 3 (Rs.bitOr (Rs.bitOr (Rs.bitOr (WANT_M12B (α := ℝ)) (WANT_M0 (α := ℝ))) (WANT_M12 (α := ℝ)))
      (WANT_M21 (α := ℝ))) ≠ 0 := by show Rs.bitAnd 3 (Rs.bitOr (Rs.bitOr (Rs.bitOr 2 4) 8) 16) ≠ 0; decide
  have w2 : Rs.bitAnd 3 (WANT_S12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 3 1 ≠ 0; decide
  have w3 : Rs.bitAnd 3 (WANT_M12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 3 2 ≠ 0; decide
  have w4 : ¬ Rs.bitAnd 3 (Rs.bitOr (WANT_M12 (α := ℝ)) (WANT_M21 (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 3 (Rs.bitOr 8 16) ≠ 0; decide
  have c1 : c1f (0 : ℝ) #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by
    simp only [c1f, id_run, id_pure, fourier_zero]
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  unfold Geodesic.lengths
  simp only [id_run, id_pure, id_bind, w1, w2, w3, w4, decide_true, decide_false, or_true, Bool.false_eq_true,
    ↓reduceIte, zero_lit, z7, a1m1f_zero, c1, show (N_SERIES (α := ℝ)) = 6 from rfl, sin_series_zero, l1, num_add,
    num_mul, num_sub, sub_self, add_zero, mul_one, one_mul, ne_eq, not_false_eq_true]

set_option maxHeartbeats 1600000 in
/-- What `inverse_start` answers on a sphere for two points off the meridian case: the exact azimuth of the
great circle, and either `-1` or the exact arc. -/
theorem start_sphere (g : Geodesic ℝ) (hf1 : g.f1 = 1) (hn : g.n = 0) (hep : g.ep2 = 0)
    (s1 c1 s2 c2 lam sl cl : ℝ) (hsl : Real.sin lam = sl) (hcl : Real.cos lam = cl) (h2 : 0 < c2) (hs : 0 < sl)
    (hp : sl ^ 2 + cl ^ 2 = 1) :
    let E := c2 * sl
    let N := c1 * s2 - s1 * c2 * cl
    let h := √(E ^ 2 + N ^ 2)
    let r := g.inverse_start s1 c1 1 s2 c2 1 lam sl cl #[0, 0, 0, 0, 0, 0, 0]
    r.1.salp1 = E / h ∧ r.1.calp1 = N / h ∧ r.2 = #[0, 0, 0, 0, 0, 0, 0] ∧
      (r.1.sig12 = -1 ∨ (r.1.sig12 = Complex.arg ⟨s1 * s2 + c1 * c2 * cl, h⟩ ∧ r.1.dnm = 1)) := by
  intro E N h r
  have E0 : 0 < E := mul_pos h2 hs
  have ne1 : (1 : ℝ) + cl ≠ 0 ∨ ¬ 0 ≤ cl := by
    by_cases c : 0 ≤ cl
    · exact Or.inl (by linarith : (0 : ℝ) < 1 + cl).ne'
    · exact Or.inr c
  have ncl : ¬ 0 ≤ cl → (1 : ℝ) - cl ≠ 0 := fun c => by
    have : (0 : ℝ) < 1 - cl := by linarith [not_le.mp c]
    exact this.ne'
  have calp : (if 0 ≤ cl then s2 * c1 - c2 * s1 + c2 * s1 * (sl * sl) / (1 + cl)
      else s2 * c1 + c2 * s1 - c2 * s1 * (sl * sl) / (1 - cl)) = N := by
    split_ifs with c
    · have d : (1 : ℝ) + cl ≠ 0 := (by linarith : (0 : ℝ) < 1 + cl).ne'
      rw [show sl * sl = (1 - cl) * (1 + cl) by linear_combination hp,
        show c2 * s1 * ((1 - cl) * (1 + cl)) / (1 + cl) = c2 * s1 * (1 - cl) by field_simp]
      simp only [N]; ring
    · have d := ncl c
      rw [show sl * sl = (1 + cl) * (1 - cl) by linear_combination hp,
        show c2 * s1 * ((1 + cl) * (1 - cl)) / (1 - cl) = c2 * s1 * (1 + cl) by field_simp]
      simp only [N]; ring
  have sq' (x : ℝ) : sq x = x * x := by simp [sq]
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have l2 : (-1.0 : ℝ) = -1 := by norm_num
  have h0 : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have pos : ¬ E ≤ 0 := not_le.mpr E0
  have nm : norm2 E N = (E / h, N / h) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, h]
  have skip (x : ℝ) : (((0.1 : ℝ) < |(0 : ℝ)| ∨ 0 ≤ x) ∨ 6.0 * |(0 : ℝ)| * Real.pi * sq c1 ≤ h) := by
    refine Or.inr ?_
    rw [abs_zero, mul_zero, zero_mul, zero_mul]
    exact h0.le
  have om (x : ℝ) : x / (1 * √(1 + 0 * sq ((s1 + s2) / 1))) = x := by simp
  have dn (x : ℝ) : √(1 + 0 * x) = 1 := by simp
  have eE : E = c2 * sl := rfl
  have eN : N = c1 * s2 - s1 * c2 * cl := rfl
  have eh : h = √(E ^ 2 + N ^ 2) := rfl
  clear_value E N h
  have er : r = g.inverse_start s1 c1 1 s2 c2 1 lam sl cl #[0, 0, 0, 0, 0, 0, 0] := rfl
  clear_value r
  rw [er]; clear er r
  have eh' : √((c2 * sl) ^ 2 + N ^ 2) = h := by rw [eh, eE]
  have pos' : ¬ c2 * sl ≤ 0 := eE ▸ pos
  have nm' : norm2 (c2 * sl) N = (E / h, N / h) := by rw [← eE]; exact nm
  have skip' (x : ℝ) : (((0.1 : ℝ) < |(0 : ℝ)| ∨ 0 ≤ x) ∨ 6.0 * |(0 : ℝ)| * Real.pi * (c1 * c1) ≤ h) := by
    have := skip x; rwa [sq'] at this
  have bsh : ∀ (p q u : Prop) [Decidable p] [Decidable q] [Decidable u],
      ((decide p && decide q && decide u) = true) = ((p ∧ q) ∧ u) := by simp
  unfold Geodesic.inverse_start
  simp only [id_run, id_pure, id_bind, hf1, hn, hep, num_mul, num_sub, num_add, num_div, num_sqrt, num_sin, num_cos,
    num_ge, num_le, num_lt, ge_iff_le, zero_mul, add_zero, Real.sqrt_one, l1, one_mul, mul_one, div_one, hsl, hcl,
    ite_self, sq', num_hypot, num_abs, num_atan2, num_neg, num_pi, bsh, zero_lit]
  by_cases sh : (0 ≤ c2 * c1 + s2 * s1 ∧ s2 * c1 - c2 * s1 < 0.5) ∧ c2 * lam < 0.5
  · by_cases sm : h < g.etol2
    · simp (config := { maxSteps := 400000 }) only [sh, sm, calp, eh', and_self, and_true, true_and, ↓reduceIte, pos', not_false_eq_true, nm', l2, or_true]
      try simp
    · simp (config := { maxSteps := 400000 }) only [sh, sm, calp, eh', and_self, and_true, true_and, and_false, ↓reduceIte, skip', pos', not_false_eq_true, nm', l2, or_true]
      try simp
  · simp (config := { maxSteps := 400000 }) only [sh, calp, eh', false_and, ↓reduceIte, skip', pos', not_false_eq_true, nm', l2, or_true]
    try simp

set_option maxHeartbeats 1600000 in
/-- At the exact azimuth, `lambda12` on a sphere lands on the target longitude, with the exact arc. -/
theorem lambda_sphere (g : Geodesic ℝ) (hf : g.f = 0) (hf1 : g.f1 = 1) (hep : g.ep2 = 0)
    (s1 c1 s2 c2 sl cl h : ℝ) (s10 : s1 < 0) (c10 : 0 < c1) (c20 : 0 < c2) (sl0 : 0 < sl)
    (u1 : s1 ^ 2 + c1 ^ 2 = 1) (u2 : s2 ^ 2 + c2 ^ 2 = 1) (hp : sl ^ 2 + cl ^ 2 = 1) (le : |s2| ≤ -s1)
    (h0 : 0 < h) (hh : h ^ 2 = (c2 * sl) ^ 2 + (c1 * s2 - s1 * c2 * cl) ^ 2) :
    let N := c1 * s2 - s1 * c2 * cl
    let r := g.lambda12 s1 c1 1 s2 c2 1 (c2 * sl / h) (N / h) sl cl Slope.Compute #[0, 0, 0, 0, 0, 0, 0]
    r.1.lam12 = 0 ∧ r.1.sig12 = Complex.arg ⟨s1 * s2 + c1 * c2 * cl, h⟩ ∧ r.1.eps = 0 ∧
      r.2 = #[0, 0, 0, 0, 0, 0, 0] := by
  intro N r
  obtain ⟨M, eM⟩ : ∃ M, M = s2 * c1 * cl - s1 * c2 := ⟨_, rfl⟩
  obtain ⟨W, eW⟩ : ∃ W, W = N ^ 2 + (s1 * c2 * sl) ^ 2 := ⟨_, rfl⟩
  have eN : N = c1 * s2 - s1 * c2 * cl := rfl
  have W0 : 0 < W := by
    have : s1 * c2 * sl ≠ 0 := mul_ne_zero (mul_ne_zero s10.ne c20.ne') sl0.ne'
    have := sq_pos_of_ne_zero this
    rw [eW]; positivity
  have cle : |cl| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have cc : c1 ≤ c2 := by
    have : s2 ^ 2 ≤ s1 ^ 2 := by
      rw [← sq_abs s2, ← neg_sq s1]; exact pow_le_pow_left₀ (abs_nonneg _) le 2
    exact (pow_le_pow_iff_left₀ c10.le c20.le two_ne_zero).mp (by linarith)
  have M0 : 0 ≤ M := by
    have a : |s2 * c1 * cl| ≤ -s1 * c2 := by
      rw [abs_mul, abs_mul, abs_of_pos c10]
      calc |s2| * c1 * |cl| ≤ |s2| * c1 * 1 := mul_le_mul_of_nonneg_left cle (by positivity)
        _ ≤ -s1 * c2 := by rw [mul_one]; exact mul_le_mul le cc c10.le (by linarith)
    have := neg_abs_le (s2 * c1 * cl)
    rw [eM]; linarith
  have M2 : N ^ 2 * c1 ^ 2 + (c2 ^ 2 - c1 ^ 2) * h ^ 2 = c2 ^ 2 * M ^ 2 := by
    rw [hh, eM, eN]
    linear_combination (c2 ^ 2 * sl ^ 2 * c1 ^ 2) * u2 - (c2 ^ 4 * sl ^ 2) * u1 -
      c2 ^ 2 * (c1 ^ 2 * s2 ^ 2 - s1 ^ 2 * c2 ^ 2) * hp
  have Wa : N * c1 * s2 - s1 * c2 * M = W := by
    rw [eW, eM, eN]; linear_combination -(s1 ^ 2 * c2 ^ 2) * hp
  have NM : N * M + c1 * c2 * sl ^ 2 * s1 * s2 = cl * W := by
    rw [eW, eM, eN]; linear_combination (s1 * s2 * c1 * c2 - s1 ^ 2 * c2 ^ 2 * cl) * hp
  have Zb : c1 * c2 * (N * M) + s1 * s2 * h ^ 2 = (s1 * s2 + c1 * c2 * cl) * W := by
    rw [hh, ← eN, eW]
    have e : N * M = cl * (N ^ 2 + (s1 * c2 * sl) ^ 2) - c1 * c2 * sl ^ 2 * s1 * s2 := by
      rw [← eW]; linarith
    rw [e]
    linear_combination -(s1 * s2 * c2 ^ 2 * sl ^ 2) * u1
  obtain ⟨q, eq⟩ : ∃ q, q = √W / h := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [eq]; exact div_pos (Real.sqrt_pos.mpr W0) h0
  have q2 : q ^ 2 = W / h ^ 2 := by rw [eq, div_pow, Real.sq_sqrt W0.le]
  have Wh : W = N ^ 2 * c1 ^ 2 + s1 ^ 2 * h ^ 2 := by
    rw [hh, ← eN, eW]; linear_combination -(N ^ 2) * u1
  have r1 : √((N / h) ^ 2 + (c2 * sl / h * s1) ^ 2) = q := by
    rw [← Real.sqrt_sq q0.le, q2, eW]; congr 1; field_simp
  have r2 : √(s1 ^ 2 + (N / h * c1) ^ 2) = q := by
    rw [← Real.sqrt_sq q0.le, q2, Wh]; congr 1; field_simp; ring
  have r3 : √(s2 ^ 2 + (M / h * c2) ^ 2) = q := by
    rw [← Real.sqrt_sq q0.le, q2]; congr 1; field_simp
    have : W = s2 ^ 2 * h ^ 2 + c2 ^ 2 * M ^ 2 := by
      rw [← M2, Wh]; linear_combination (h ^ 2) * u1 - (h ^ 2) * u2
    linear_combination -this
  have salp2 : (if ¬c2 = c1 then c2 * sl / h * c1 / c2 else c2 * sl / h) = c1 * sl / h := by
    split_ifs with c
    · rw [c]
    · field_simp
  have root : √((N / h * c1) * (N / h * c1) + (c2 - c1) * (c1 + c2)) / c2 = M / h := by
    have : (N / h * c1) * (N / h * c1) + (c2 - c1) * (c1 + c2) = (c2 * M / h) ^ 2 := by
      field_simp; linear_combination M2
    rw [this, Real.sqrt_sq (div_nonneg (mul_nonneg c20.le M0) h0.le)]
    field_simp
  have other : (s1 - s2) * (s1 + s2) = (c2 - c1) * (c1 + c2) := by linear_combination u1 - u2
  have calp2 : (if ¬c2 = c1 ∨ ¬|s2| = -s1 then
      √((N / h * c1) * (N / h * c1) + (if c1 < -s1 then (c2 - c1) * (c1 + c2) else (s1 - s2) * (s1 + s2))) / c2
      else |N / h|) = M / h := by
    rw [other, ite_self]
    split_ifs with c
    · exact root
    · rw [not_or, not_not, not_not] at c
      have : N ^ 2 = M ^ 2 := by
        have e := M2
        rw [c.1] at e
        exact mul_right_cancel₀ (pow_ne_zero 2 c10.ne') (by linear_combination e)
      rw [abs_div, abs_of_pos h0, ← abs_of_nonneg M0, (sq_eq_sq_iff_abs_eq_abs N M).mp this]
  have a1 : N / h * c1 / q * (s2 / q) - s1 / q * (M / h * c2 / q) = h := by
    have : N / h * c1 / q * (s2 / q) - s1 / q * (M / h * c2 / q) = (N * c1 * s2 - s1 * c2 * M) / h / q ^ 2 := by
      field_simp
    rw [this, Wa, q2]; field_simp
  have b1 : N / h * c1 / q * (M / h * c2 / q) + s1 / q * (s2 / q) = s1 * s2 + c1 * c2 * cl := by
    have : N / h * c1 / q * (M / h * c2 / q) + s1 / q * (s2 / q) =
        (c1 * c2 * (N * M) + s1 * s2 * h ^ 2) / h ^ 2 / q ^ 2 := by field_simp
    rw [this, Zb, q2]; field_simp
  obtain ⟨k, ek⟩ : ∃ k, k = c1 * c2 * W / h ^ 2 := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [ek]; positivity
  have so : N / h * c1 * (c2 * sl / h * c1 * s2) - c2 * sl / h * c1 * s1 * (M / h * c2) = k * sl := by
    have : N / h * c1 * (c2 * sl / h * c1 * s2) - c2 * sl / h * c1 * s1 * (M / h * c2) =
        c1 * c2 * sl * (N * c1 * s2 - s1 * c2 * M) / h ^ 2 := by field_simp
    rw [this, Wa, ek]; ring
  have co : N / h * c1 * (M / h * c2) + c2 * sl / h * c1 * s1 * (c2 * sl / h * c1 * s2) = k * cl := by
    have : N / h * c1 * (M / h * c2) + c2 * sl / h * c1 * s1 * (c2 * sl / h * c1 * s2) =
        c1 * c2 * (N * M + c1 * c2 * sl ^ 2 * s1 * s2) / h ^ 2 := by field_simp
    rw [this, NM, ek]; ring
  have eta : Complex.arg ⟨k * cl * cl + k * sl * sl, k * sl * cl - k * cl * sl⟩ = 0 := by
    have : (⟨k * cl * cl + k * sl * sl, k * sl * cl - k * cl * sl⟩ : ℂ) = (k : ℂ) := by
      apply Complex.ext
      · simp; linear_combination k * hp
      · simp; ring
    rw [this, Complex.arg_ofReal_of_nonneg k0.le]
  have mx : max 0 (k * sl) = k * sl := max_eq_right (mul_pos k0 sl0).le
  have mh : max 0 h = h := max_eq_right h0.le
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have l2 : (2.0 : ℝ) = 2 := by norm_num
  have sq' (x : ℝ) : sq x = x * x := by simp [sq]
  have s1n : ¬ s1 = 0 := s10.ne
  have er : r = g.lambda12 s1 c1 1 s2 c2 1 (c2 * sl / h) (N / h) sl cl Slope.Compute #[0, 0, 0, 0, 0, 0, 0] := rfl
  clear_value r N
  rw [er]; clear er r
  unfold Geodesic.lambda12
  simp only [id_run, id_pure, id_bind, hf, hf1, hep, num_eq, zero_lit, s1n, false_and, ↓reduceIte, num_mul, num_hypot, r1,
    norm2, r2, num_div, num_abs, num_neg, num_lt, num_add, num_sub, num_sqrt, sq', salp2, calp2, r3, a1, num_max, mh,
    add_zero, b1, so, co, mx, num_atan2, eta, mul_zero, zero_add, l1, l2, Real.sqrt_one, zero_div, c3f_zero, neg_zero,
    zero_mul, sin_series_zero, apply_ite Prod.snd, apply_ite Prod.fst, lengths_keeps, ite_self]
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

end ProjModel.Gen.geodesic.MoreG3b
