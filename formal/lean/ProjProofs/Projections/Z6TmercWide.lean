import ProjProofs.Projections.TmercOffRound

/-! # The two Krüger series of `tmerc` cancel in the complex plane, with an error explicit in the width of the strip -/

namespace ProjModel.TmercWide

open Real LemmasB ProjModel.Gen ProjModel.Gen.projmath ProjModel.Gen.tmerc TmercOff

private noncomputable def evalC (l : List (ℤ × ℕ × ℕ)) (n : ℝ) (c : ℂ) : ℂ :=
  (l.map fun t => (t.1 : ℂ) * (n : ℂ) ^ t.2.1 * c ^ t.2.2).sum

private theorem evalC_ofReal (l : List (ℤ × ℕ × ℕ)) (n x : ℝ) : evalC l n x = (evalList l n x : ℂ) := by
  unfold evalC evalList
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

private theorem evalC_diff (l : List (ℤ × ℕ × ℕ)) (n : ℝ) : Differentiable ℂ (evalC l n) := by
  unfold evalC
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons]; exact Differentiable.add (by fun_prop) ih

private theorem evalC_wide (l : List (ℤ × ℕ × ℕ)) (r B : ℚ) {n q : ℝ} {c : ℂ} (hq : 1 ≤ q)
    (hn : |n| * q ≤ r) (hc : ‖c‖ ≤ q) (hd : ∀ t ∈ l, t.2.2 ≤ t.2.1 + 6)
    (hb : (l.map fun t => |(t.1 : ℚ)| * r ^ t.2.1).sum ≤ B) : ‖evalC l n c‖ ≤ q ^ 6 * (B : ℝ) := by
  have q0 : 0 ≤ q := by linarith
  have key : ‖evalC l n c‖ ≤ q ^ 6 * ((l.map fun t => |(t.1 : ℚ)| * r ^ t.2.1).sum : ℚ) := by
    unfold evalC
    clear hb
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons]
      push_cast
      rw [mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖c‖ ^ t.2.2 ≤ q ^ (t.2.1 + 6) :=
          (pow_le_pow_left₀ (norm_nonneg _) hc _).trans (pow_le_pow_right₀ hq (hd t (by simp)))
        calc |(t.1 : ℝ)| * |n| ^ t.2.1 * ‖c‖ ^ t.2.2 ≤ |(t.1 : ℝ)| * |n| ^ t.2.1 * q ^ (t.2.1 + 6) := by gcongr
          _ = q ^ 6 * (|(t.1 : ℝ)| * (|n| * q) ^ t.2.1) := by rw [mul_pow, pow_add]; ring
          _ ≤ q ^ 6 * (|(t.1 : ℝ)| * (r : ℝ) ^ t.2.1) := by gcongr
      · have := ih (fun u hu => hd u (by simp [hu]))
        push_cast at this
        exact this
  exact key.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity))

private noncomputable def leftC (f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 : ℝ) (c : ℂ) : ℂ :=
  let A : ℂ := f1 + f2 * (2 * c) + f3 * (4 * c ^ 2 - 1) + f4 * (8 * c ^ 3 - 4 * c) + f5 * (16 * c ^ 4 - 12 * c ^ 2 + 1) +
    f6 * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c)
  let t := 2 * A
  let q := (1 - c ^ 2) * t ^ 2
  A + g1 * (1 - q / 2 + q ^ 2 / 24 + c * (t * (1 - q / 6 + q ^ 2 / 120))) +
    g2 * (2 * c * (1 - 2 * q + 2 / 3 * q ^ 2) + (2 * c ^ 2 - 1) * (2 * t * (1 - 2 / 3 * q))) +
    g3 * ((4 * c ^ 2 - 1) * (1 - 9 / 2 * q) + (4 * c ^ 3 - 3 * c) * (3 * t * (1 - 3 / 2 * q))) +
    g4 * ((8 * c ^ 3 - 4 * c) * (1 - 8 * q) + (8 * c ^ 4 - 8 * c ^ 2 + 1) * (4 * t)) +
    g5 * (16 * c ^ 4 - 12 * c ^ 2 + 1 + (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) * (5 * t)) +
    g6 * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c)

set_option maxHeartbeats 4000000 in
private theorem leftC_eq (n : ℝ) (c : ℂ) : leftC (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n *
    (7891 / 37800))))))) (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) (n ^ 3 *
    ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n *
    (6601661 / 7257600)))) (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) (n ^ 6 * (212378941 / 319334400)) (n ^ 1 * ((-(1 / 2)) + n *
    ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800)))))))) (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n *
    ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) (n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 /
    90720)))))) (n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) (n ^ 5 * ((-(4583 / 161280)) + n * (108847 / 3991680)))
    (n ^ 6 * (-(20648693 / 638668800))) c = (n : ℂ) ^ 7 * ((evalC transverse1 n c + evalC transverse2 n c + evalC transverse3 n c + evalC
    transverse4 n c + evalC transverse5 n c + evalC transverse6 n c + evalC transverse7 n c + evalC transverse8 n c + evalC transverse9 n c + evalC
    transverse10 n c + evalC transverse11 n c + evalC transverse12 n c + evalC transverse13 n c + evalC transverse14 n c + evalC transverse15 n c)
    / 29419250894357747169038898529566720000000000000) := by
  have h : (fun c => leftC (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800)))))))
      (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) (n ^ 3 * ((61 / 240) + n *
      ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 /
      7257600)))) (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) (n ^ 6 * (212378941 / 319334400)) (n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) +
      n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800)))))))) (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 /
      1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) (n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 /
      90720)))))) (n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) (n ^ 5 * ((-(4583 / 161280)) + n * (108847 /
      3991680))) (n ^ 6 * (-(20648693 / 638668800))) c) = fun c => (n : ℂ) ^ 7 * ((evalC transverse1 n c + evalC transverse2 n c + evalC
      transverse3 n c + evalC transverse4 n c + evalC transverse5 n c + evalC transverse6 n c + evalC transverse7 n c + evalC transverse8 n c +
      evalC transverse9 n c + evalC transverse10 n c + evalC transverse11 n c + evalC transverse12 n c + evalC transverse13 n c + evalC
      transverse14 n c + evalC transverse15 n c) / 29419250894357747169038898529566720000000000000) := by
    refine AnalyticOnNhd.eq_of_frequently_eq (𝕜 := ℂ) (z₀ := 0) ?_ ?_ ?_
    · refine fun z _ => Differentiable.analyticAt ?_ z
      unfold leftC
      fun_prop
    · refine fun z _ => Differentiable.analyticAt ?_ z
      refine (differentiable_const _).mul (Differentiable.div_const ?_ _)
      exact (((((((((((((((evalC_diff transverse1 n).add (evalC_diff transverse2 n)).add (evalC_diff transverse3 n)).add (evalC_diff transverse4
          n)).add (evalC_diff transverse5 n)).add (evalC_diff transverse6 n)).add (evalC_diff transverse7 n)).add (evalC_diff transverse8 n)).add
          (evalC_diff transverse9 n)).add (evalC_diff transverse10 n)).add (evalC_diff transverse11 n)).add (evalC_diff transverse12 n)).add
          (evalC_diff transverse13 n)).add (evalC_diff transverse14 n)).add (evalC_diff transverse15 n))
    · have hr : ∀ x : ℝ, leftC (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 /
        37800))))))) (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) (n ^ 3 * ((61 /
        240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n *
        (6601661 / 7257600)))) (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) (n ^ 6 * (212378941 / 319334400)) (n ^ 1 * ((-(1 / 2)) + n
        * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800)))))))) (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15))
        + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) (n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n *
        (-(5569 / 90720)))))) (n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) (n ^ 5 * ((-(4583 / 161280)) + n * (108847
        / 3991680))) (n ^ 6 * (-(20648693 / 638668800))) (x : ℂ) = (n : ℂ) ^ 7 * ((evalC transverse1 n (x : ℂ) + evalC transverse2 n (x : ℂ) +
        evalC transverse3 n (x : ℂ) + evalC transverse4 n (x : ℂ) + evalC transverse5 n (x : ℂ) + evalC transverse6 n (x : ℂ) + evalC transverse7 n
        (x : ℂ) + evalC transverse8 n (x : ℂ) + evalC transverse9 n (x : ℂ) + evalC transverse10 n (x : ℂ) + evalC transverse11 n (x : ℂ) + evalC
        transverse12 n (x : ℂ) + evalC transverse13 n (x : ℂ) + evalC transverse14 n (x : ℂ) + evalC transverse15 n (x : ℂ)) /
        29419250894357747169038898529566720000000000000) := by
        intro x
        have k := congrArg (fun y : ℝ => (y : ℂ)) (transverse_left n x)
        simp only [evalC_ofReal]
        unfold left at k
        unfold leftC
        push_cast at k ⊢
        exact k
      have t : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun x hx => by simpa using hx
      exact t.frequently (Filter.Eventually.of_forall (f := nhdsWithin (0 : ℝ) {0}ᶜ) hr).frequently
  exact congrFun h c

theorem z6_exp_rem (x C S : ℂ) (m : ℕ) (h : ‖x‖ / m.succ ≤ 1 / 2)
    (h1 : C + S * Complex.I = ∑ j ∈ Finset.range m, (x * Complex.I) ^ j / (j.factorial : ℂ))
    (h2 : C - S * Complex.I = ∑ j ∈ Finset.range m, (-x * Complex.I) ^ j / (j.factorial : ℂ)) :
    ‖Complex.cos x - C‖ ≤ ‖x‖ ^ m / m.factorial * 2 ∧ ‖Complex.sin x - S‖ ≤ ‖x‖ ^ m / m.factorial * 2 := by
  have n1 : ‖x * Complex.I‖ = ‖x‖ := by simp
  have n2 : ‖-x * Complex.I‖ = ‖x‖ := by simp
  have b1 := Complex.exp_bound' (x := x * Complex.I) (n := m) (by rw [n1]; exact h)
  have b2 := Complex.exp_bound' (x := -x * Complex.I) (n := m) (by rw [n2]; exact h)
  rw [n1, ← h1] at b1
  rw [n2, ← h2] at b2
  have e1 : Complex.exp (x * Complex.I) = Complex.cos x + Complex.sin x * Complex.I := Complex.exp_mul_I x
  have e2 : Complex.exp (-x * Complex.I) = Complex.cos x - Complex.sin x * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  obtain ⟨u, hu⟩ : ∃ u, u = Complex.exp (x * Complex.I) - (C + S * Complex.I) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Complex.exp (-x * Complex.I) - (C - S * Complex.I) := ⟨_, rfl⟩
  rw [← hu] at b1
  rw [← hv] at b2
  have c : Complex.cos x - C = (u + v) / 2 := by rw [hu, hv, e1, e2]; ring
  have s : (Complex.sin x - S) * Complex.I = (u - v) / 2 := by rw [hu, hv, e1, e2]; ring
  constructor
  · rw [c, norm_div, Complex.norm_two]
    linarith [norm_add_le u v]
  · have : ‖Complex.sin x - S‖ = ‖(u - v) / 2‖ := by rw [← s, norm_mul, Complex.norm_I, mul_one]
    rw [this, norm_div, Complex.norm_two]
    linarith [norm_sub_le u v]

private theorem harmonic (M : ℝ) (w x C S : ℂ) (m : ℕ) (hw : ‖Complex.sin w‖ ≤ M ∧ ‖Complex.cos w‖ ≤ M)
    (h : ‖Complex.cos x - C‖ ≤ ‖x‖ ^ m / m.factorial * 2 ∧ ‖Complex.sin x - S‖ ≤ ‖x‖ ^ m / m.factorial * 2)
    (g r : ℝ) (hr : ‖x‖ ≤ r) :
    ‖(g : ℂ) * Complex.sin (w + x) - g * (Complex.sin w * C + Complex.cos w * S)‖ ≤
      |g| * (4 * M * (r ^ m / m.factorial)) := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have e : Complex.sin (w + x) - (Complex.sin w * C + Complex.cos w * S) =
      Complex.sin w * (Complex.cos x - C) + Complex.cos w * (Complex.sin x - S) := by rw [Complex.sin_add]; ring
  have hp : ‖x‖ ^ m / m.factorial ≤ r ^ m / m.factorial := by gcongr
  have h0 : 0 ≤ r ^ m / (m.factorial : ℝ) := le_trans (by positivity) hp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have a := mul_le_mul hw.1 (h.1.trans (mul_le_mul_of_nonneg_right hp two_pos.le)) (norm_nonneg _) ((norm_nonneg _).trans hw.1)
  have b := mul_le_mul hw.2 (h.2.trans (mul_le_mul_of_nonneg_right hp two_pos.le)) (norm_nonneg _) ((norm_nonneg _).trans hw.1)
  linarith

theorem z6_strip (w : ℂ) (y : ℝ) (h : |w.im| ≤ y) :
    ‖Complex.sin w‖ ≤ Real.cosh y ∧ ‖Complex.cos w‖ ≤ Real.cosh y := by
  have hc : Real.cosh w.im ≤ Real.cosh y := by
    rw [Real.cosh_le_cosh]; exact h.trans (le_abs_self _)
  have e : Complex.exp (w * Complex.I) = Complex.cos w + Complex.sin w * Complex.I := Complex.exp_mul_I w
  have e' : Complex.exp (-w * Complex.I) = Complex.cos w - Complex.sin w * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have n1 : ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have n2 : ‖Complex.exp (-w * Complex.I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have s : Real.exp (-w.im) + Real.exp w.im = 2 * Real.cosh w.im := by rw [Real.cosh_eq]; ring
  constructor
  · have : ‖Complex.sin w‖ = ‖(Complex.exp (w * Complex.I) - Complex.exp (-w * Complex.I)) / 2‖ := by
      rw [e, e', show (Complex.cos w + Complex.sin w * Complex.I - (Complex.cos w - Complex.sin w * Complex.I)) / 2 =
        Complex.sin w * Complex.I by ring, norm_mul, Complex.norm_I, mul_one]
    rw [this, norm_div, Complex.norm_two]
    linarith [norm_sub_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))]
  · have : ‖Complex.cos w‖ = ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖ := by
      rw [e, e']; congr 1; ring
    rw [this, norm_div, Complex.norm_two]
    linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))]

private theorem cosh_multiple (x : ℝ) (k : ℕ) : Real.cosh ((k + 1) * x) ≤ 2 ^ k * Real.cosh x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (((k + 1 : ℕ) : ℝ) + 1) * x = (k + 1) * x + x := by push_cast; ring
    have s : ∀ y : ℝ, |Real.sinh y| ≤ Real.cosh y := fun y => by
      rw [Real.abs_sinh]; exact (Real.sinh_lt_cosh _).le.trans_eq (Real.cosh_abs y)
    have p : Real.sinh ((k + 1) * x) * Real.sinh x ≤ Real.cosh ((k + 1) * x) * Real.cosh x :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (s _) (s _) (abs_nonneg _) (Real.cosh_pos _).le)
    rw [e, Real.cosh_add]
    have := mul_le_mul_of_nonneg_right ih (Real.cosh_pos x).le
    calc _ ≤ 2 * (Real.cosh ((k + 1) * x) * Real.cosh x) := by linarith
      _ ≤ 2 * (2 ^ k * Real.cosh x ^ (k + 1) * Real.cosh x) := by linarith
      _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- The forward series then the inverse one, at a complex point `z` whose imaginary part is as large as wanted: with `q` a bound of
`cosh (2 Im z)` and `|n| q ≤ 1/20`, what is left is at most `460 (|n| q)^7`. -/
theorem z6_series_cancel {n q : ℝ} (hn : |n| ≤ 1 / 100) (z : ℂ) (hz : Real.cosh (2 * z.im) ≤ q) (hX : |n| * q ≤ 1 / 20) (a u : Array ℝ)
    (ha : a = (auxlat_coeffs n .Conformal .Rectifying).getD default)
    (hu : u = (auxlat_coeffs n .Rectifying .Conformal).getD default) :
    ‖series a z + series u (z + series a z)‖ ≤ 460 * (|n| * q) ^ 7 ∧ ‖series a z‖ ≤ 11 / 20 * (|n| * q) := by
  rw [chi_to_mu, Option.getD_some] at ha
  rw [mu_to_chi, Option.getD_some] at hu
  have f1 := coef_bound [(75600, 0, 0), (-100800, 1, 0), (47250, 2, 0), (34440, 3, 0), (-66675, 4, 0), (31564, 5, 0)] 151200 (by norm_num) ((51 /
      100)) (by decide +kernel) hn (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 /
      37800))))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f2 := coef_bound [(524160, 0, 0), (-1161216, 1, 0), (748608, 2, 0), (863232, 3, 0), (-1983433, 4, 0)] 1935360 (by norm_num) ((7 / 25)) (by
      decide +kernel) hn (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f3 := coef_bound [(184464, 0, 0), (-533952, 1, 0), (406647, 2, 0), (670412, 3, 0)] 725760 (by norm_num) ((27 / 100)) (by decide +kernel) hn
      (n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f4 := coef_bound [(2230245, 0, 0), (-7732800, 1, 0), (6601661, 2, 0)] 7257600 (by norm_num) ((8 / 25)) (by decide +kernel) hn (n ^ 4 *
      ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600)))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f5 := coef_bound [(3438171, 0, 0), (-13675556, 1, 0)] 7983360 (by norm_num) ((9 / 20)) (by decide +kernel) hn (n ^ 5 * ((34729 / 80640) + n
      * (-(3418889 / 1995840)))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f6 := coef_bound [(212378941, 0, 0)] 319334400 (by norm_num) ((67 / 100)) (by decide +kernel) hn (n ^ 6 * (212378941 / 319334400)) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g1 := coef_bound [(-1209600, 0, 0), (1612800, 1, 0), (-932400, 2, 0), (6720, 3, 0), (382725, 4, 0), (-384796, 5, 0)] 2419200 (by norm_num)
      ((51 / 100)) (by decide +kernel) hn (n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199
      / 604800)))))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g2 := coef_bound [(-80640, 0, 0), (-258048, 1, 0), (1174656, 2, 0), (-1695744, 3, 0), (1118711, 4, 0)] 3870720 (by norm_num) ((3 / 100)) (by
      decide +kernel) hn (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g3 := coef_bound [(-12852, 0, 0), (15984, 1, 0), (16929, 2, 0), (-22276, 3, 0)] 362880 (by norm_num) ((1 / 25)) (by decide +kernel) hn (n ^
      3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 / 90720)))))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g4 := coef_bound [(-197865, 0, 0), (158400, 1, 0), (830251, 2, 0)] 7257600 (by norm_num) ((3 / 100)) (by decide +kernel) hn (n ^ 4 *
      ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g5 := coef_bound [(-453717, 0, 0), (435388, 1, 0)] 15966720 (by norm_num) ((3 / 100)) (by decide +kernel) hn (n ^ 5 * ((-(4583 / 161280)) +
      n * (108847 / 3991680))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g6 := coef_bound [(-20648693, 0, 0)] 638668800 (by norm_num) ((1 / 25)) (by decide +kernel) hn (n ^ 6 * (-(20648693 / 638668800))) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have a0 := abs_nonneg n
  push_cast at f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6
  have q1 : 1 ≤ q := (Real.one_le_cosh _).trans hz
  have q0 : 0 ≤ q := by linarith
  obtain ⟨X, hXd⟩ : ∃ X, X = |n| * q := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hXd]; positivity
  have hX' : X ≤ 1 / 20 := hXd ▸ hX
  have hn' : |n| * q ≤ ((1 / 20 : ℚ) : ℝ) := by push_cast; exact hX
  obtain ⟨c, hcd⟩ : ∃ c, c = Complex.cos (2 * z) := ⟨_, rfl⟩
  have i2 : (2 * z).im = 2 * z.im := by simp
  have hq2 : Real.cosh |2 * z.im| ≤ q := by rw [Real.cosh_abs]; exact hz
  have hc : ‖c‖ ≤ q := hcd ▸ (z6_strip _ |2 * z.im| (by rw [i2])).2.trans hq2
  have hs1 : ‖Complex.sin (2 * z)‖ ≤ q := (z6_strip _ |2 * z.im| (by rw [i2])).1.trans hq2
  have hw : ∀ (k : ℝ) (j : ℕ), k = j + 1 →
      ‖Complex.sin ((k : ℂ) * (2 * z))‖ ≤ 2 ^ j * q ^ (j + 1) ∧ ‖Complex.cos ((k : ℂ) * (2 * z))‖ ≤ 2 ^ j * q ^ (j + 1) := by
    intro k j hk
    have k0 : 0 ≤ k := by rw [hk]; positivity
    have im : |((k : ℂ) * (2 * z)).im| ≤ (j + 1) * |2 * z.im| := by
      rw [show ((k : ℂ) * (2 * z)).im = k * (2 * z.im) by simp, abs_mul, abs_of_nonneg k0, hk]
    have m : Real.cosh ((j + 1) * |2 * z.im|) ≤ 2 ^ j * q ^ (j + 1) :=
      (cosh_multiple _ j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos _).le hq2 _) (by positivity))
    exact ⟨(z6_strip _ _ im).1.trans m, (z6_strip _ _ im).2.trans m⟩
  have sc : ∀ (F f : ℝ) (k j : ℕ), |F| ≤ f * |n| ^ (k + 1) → j = k → |F| * (2 ^ j * q ^ (j + 1)) ≤ f * 2 ^ k * X ^ (k + 1) := by
    intro F f k j h hj
    subst hj
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [hXd, mul_pow]; ring
  obtain ⟨F1, hF1⟩ : ∃ x, x = n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800))))))
      := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ x, x = n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360)))))) := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ x, x = n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440)))) := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ x, x = n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600))) := ⟨_, rfl⟩
  obtain ⟨F5, hF5⟩ : ∃ x, x = n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840))) := ⟨_, rfl⟩
  obtain ⟨F6, hF6⟩ : ∃ x, x = n ^ 6 * (212378941 / 319334400) := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ x, x = n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 /
      604800))))))) := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ x, x = n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720))))) := ⟨_,
      rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ x, x = n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 / 90720))))) := ⟨_, rfl⟩
  obtain ⟨G4, hG4⟩ : ∃ x, x = n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600))) := ⟨_, rfl⟩
  obtain ⟨G5, hG5⟩ : ∃ x, x = n ^ 5 * ((-(4583 / 161280)) + n * (108847 / 3991680)) := ⟨_, rfl⟩
  obtain ⟨G6, hG6⟩ : ∃ x, x = n ^ 6 * (-(20648693 / 638668800)) := ⟨_, rfl⟩
  have lc := leftC_eq n c
  rw [← hF1, ← hF2, ← hF3, ← hF4, ← hF5, ← hF6] at lc ha
  rw [← hG1, ← hG2, ← hG3, ← hG4, ← hG5, ← hG6] at lc hu
  rw [← hF1] at f1
  rw [← hF2] at f2
  rw [← hF3] at f3
  rw [← hF4] at f4
  rw [← hF5] at f5
  rw [← hF6] at f6
  rw [← hG1] at g1
  rw [← hG2] at g2
  rw [← hG3] at g3
  rw [← hG4] at g4
  rw [← hG5] at g5
  rw [← hG6] at g6
  have l1 := evalC_wide transverse1 (1 / 20) ((3808 / 10) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l2 := evalC_wide transverse2 (1 / 20) ((3 / 100) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l3 := evalC_wide transverse3 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l4 := evalC_wide transverse4 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l5 := evalC_wide transverse5 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l6 := evalC_wide transverse6 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l7 := evalC_wide transverse7 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l8 := evalC_wide transverse8 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l9 := evalC_wide transverse9 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l10 := evalC_wide transverse10 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l11 := evalC_wide transverse11 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l12 := evalC_wide transverse12 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l13 := evalC_wide transverse13 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l14 := evalC_wide transverse14 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have l15 := evalC_wide transverse15 (1 / 20) ((1 / 1000) * 29419250894357747169038898529566720000000000000) q1 hn' hc (by decide +kernel)
    (by decide +kernel)
  have hL : ‖leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c‖ ≤ 381 * (|n| ^ 7 * q ^ 6) := by
    rw [lc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, show 381 * (|n| ^ 7 * q ^ 6) = |n| ^ 7 * (381 * q ^ 6) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    refine (((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _
        _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add l1 l2)) l3)) l4)) l5)) l6))
        l7)) l8)) l9)) l10)) l11)) l12)) l13)) l14)) l15)).trans (show _ ≤ 381 * q ^ 6 * 29419250894357747169038898529566720000000000000 from ?_))
    have q6 : 0 ≤ q ^ 6 := by positivity
    push_cast
    nlinarith only [q6]
  have sm : ∀ (x : Array ℝ) (y1 y2 y3 y4 y5 y6 : ℝ), x = #[y1, y2, y3, y4, y5, y6] → ∀ w : ℂ,
      series x w = y1 * Complex.sin (2 * w) + y2 * Complex.sin (2 * (2 * w)) + y3 * Complex.sin (3 * (2 * w)) +
        y4 * Complex.sin (4 * (2 * w)) + y5 * Complex.sin (5 * (2 * w)) + y6 * Complex.sin (6 * (2 * w)) := by
    intro x y1 y2 y3 y4 y5 y6 hx w
    subst hx
    unfold series
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Rs.idx]
    ring_nf
  obtain ⟨B, hB⟩ : ∃ B, B = series a z := ⟨_, rfl⟩
  have m : ∀ (y f k : ℝ) (j : ℕ), |y| ≤ f * |n| ^ (j + 1) → k = j + 1 →
      ‖(y : ℂ) * Complex.sin ((k : ℂ) * (2 * z))‖ ≤ f * 2 ^ j * X ^ (j + 1) := by
    intro y f k j h hk
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hw k j hk).1 (abs_nonneg _)).trans (sc y f j j h rfl)
  have hBX : ‖B‖ ≤ 1083 / 2000 * X := by
    have m1 := m F1 _ 1 0 f1 (by norm_num)
    have m2 := m F2 _ 2 1 f2 (by norm_num)
    have m3 := m F3 _ 3 2 f3 (by norm_num)
    have m4 := m F4 _ 4 3 f4 (by norm_num)
    have m5 := m F5 _ 5 4 f5 (by norm_num)
    have m6 := m F6 _ 6 5 f6 (by norm_num)
    push_cast at m1 m2 m3 m4 m5 m6
    rw [one_mul] at m1
    rw [hB, sm a _ _ _ _ _ _ ha]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add m1 m2)) m3)) m4)) m5)) m6)).trans ?_
    have pw : ∀ k : ℕ, X ^ (k + 1) ≤ (1 / 20) ^ k * X := fun k => by
      rw [pow_succ]; gcongr
    have p2 := pw 1
    have p3 := pw 2
    have p4 := pw 3
    have p5 := pw 4
    have p6 := pw 5
    norm_num at p2 p3 p4 p5 p6 ⊢
    linarith
  refine ⟨?_, hB ▸ hBX.trans (by rw [← hXd]; linarith)⟩
  rw [← hB, sm u _ _ _ _ _ _ hu]
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * B := ⟨_, rfl⟩
  have htn : ‖t‖ ≤ 1083 / 1000 * X := by rw [ht, norm_mul, Complex.norm_two]; linarith
  have hk : ∀ k : ℝ, 0 ≤ k → ‖(k : ℂ) * t‖ ≤ k * (1083 / 1000 * X) := fun k h => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h]; gcongr
  have kb : ∀ (k : ℝ) (m : ℕ), 0 ≤ k → k ≤ 6 → 1 ≤ m → ‖(k : ℂ) * t‖ / m.succ ≤ 1 / 2 := by
    intro k m h0 h1 hm
    have h2 : (2 : ℝ) ≤ m.succ := by exact_mod_cast Nat.succ_le_succ hm
    have h3 : ‖(k : ℂ) * t‖ ≤ 1 := (hk k h0).trans (by nlinarith)
    rw [div_le_iff₀ (by linarith)]; linarith
  have r1 := z6_exp_rem (((1 : ℝ) : ℂ) * t) (1 - (((1 : ℝ) : ℂ) * t) ^ 2 / 2 + (((1 : ℝ) : ℂ) * t) ^ 4 / 24)
    ((((1 : ℝ) : ℂ) * t) - (((1 : ℝ) : ℂ) * t) ^ 3 / 6 + (((1 : ℝ) : ℂ) * t) ^ 5 / 120) 6
    (kb 1 6 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
  have r2 := z6_exp_rem (((2 : ℝ) : ℂ) * t) (1 - (((2 : ℝ) : ℂ) * t) ^ 2 / 2 + (((2 : ℝ) : ℂ) * t) ^ 4 / 24)
    ((((2 : ℝ) : ℂ) * t) - (((2 : ℝ) : ℂ) * t) ^ 3 / 6) 5 (kb 2 5 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
  have r3 := z6_exp_rem (((3 : ℝ) : ℂ) * t) (1 - (((3 : ℝ) : ℂ) * t) ^ 2 / 2)
    ((((3 : ℝ) : ℂ) * t) - (((3 : ℝ) : ℂ) * t) ^ 3 / 6) 4 (kb 3 4 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
  have r4 := z6_exp_rem (((4 : ℝ) : ℂ) * t) (1 - (((4 : ℝ) : ℂ) * t) ^ 2 / 2) (((4 : ℝ) : ℂ) * t) 3
    (kb 4 3 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
  have r5 := z6_exp_rem (((5 : ℝ) : ℂ) * t) 1 (((5 : ℝ) : ℂ) * t) 2 (kb 5 2 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ]
        try ring) (by simp [Finset.sum_range_succ]
                      try ring)
  have r6 := z6_exp_rem (((6 : ℝ) : ℂ) * t) 1 0 1 (kb 6 1 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ]) (by simp [Finset.sum_range_succ])
  have a1 := harmonic _ (((1 : ℝ) : ℂ) * (2 * z)) _ _ _ 6 (hw 1 0 (by norm_num)) r1 G1 _ (hk 1 (by norm_num))
  have a2 := harmonic _ (((2 : ℝ) : ℂ) * (2 * z)) _ _ _ 5 (hw 2 1 (by norm_num)) r2 G2 _ (hk 2 (by norm_num))
  have a3 := harmonic _ (((3 : ℝ) : ℂ) * (2 * z)) _ _ _ 4 (hw 3 2 (by norm_num)) r3 G3 _ (hk 3 (by norm_num))
  have a4 := harmonic _ (((4 : ℝ) : ℂ) * (2 * z)) _ _ _ 3 (hw 4 3 (by norm_num)) r4 G4 _ (hk 4 (by norm_num))
  have a5 := harmonic _ (((5 : ℝ) : ℂ) * (2 * z)) _ _ _ 2 (hw 5 4 (by norm_num)) r5 G5 _ (hk 5 (by norm_num))
  have a6 := harmonic _ (((6 : ℝ) : ℂ) * (2 * z)) _ _ _ 1 (hw 6 5 (by norm_num)) r6 G6 _ (hk 6 (by norm_num))
  push_cast [Nat.factorial] at a1 a2 a3 a4 a5 a6
  simp only [one_mul] at a1
  rw [show 2 * z + t = 2 * (z + B) by rw [ht]; ring] at a1
  rw [show 2 * (2 * z) + 2 * t = 2 * (2 * (z + B)) by rw [ht]; ring] at a2
  rw [show 3 * (2 * z) + 3 * t = 3 * (2 * (z + B)) by rw [ht]; ring] at a3
  rw [show 4 * (2 * z) + 4 * t = 4 * (2 * (z + B)) by rw [ht]; ring] at a4
  rw [show 5 * (2 * z) + 5 * t = 5 * (2 * (z + B)) by rw [ht]; ring] at a5
  rw [show 6 * (2 * z) + 6 * t = 6 * (2 * (z + B)) by rw [ht]; ring] at a6
  have hBs : B = F1 * Complex.sin (2 * z) + F2 * Complex.sin (2 * (2 * z)) + F3 * Complex.sin (3 * (2 * z)) +
      F4 * Complex.sin (4 * (2 * z)) + F5 * Complex.sin (5 * (2 * z)) + F6 * Complex.sin (6 * (2 * z)) := by
    rw [hB, sm a _ _ _ _ _ _ ha]
  have next : ∀ k : ℂ, Complex.sin ((k + 2) * (2 * z)) =
      2 * c * Complex.sin ((k + 1) * (2 * z)) - Complex.sin (k * (2 * z)) ∧
      Complex.cos ((k + 2) * (2 * z)) = 2 * c * Complex.cos ((k + 1) * (2 * z)) - Complex.cos (k * (2 * z)) := by
    intro k
    rw [show (k + 2) * (2 * z) = (k + 1) * (2 * z) + 2 * z by ring,
      show k * (2 * z) = (k + 1) * (2 * z) - 2 * z by ring, Complex.sin_add, Complex.sin_sub, Complex.cos_add,
      Complex.cos_sub, hcd]
    constructor <;> ring
  obtain ⟨s, hsd⟩ : ∃ s, s = Complex.sin (2 * z) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 - c ^ 2 := by
    rw [hsd, hcd]; linear_combination Complex.sin_sq_add_cos_sq (2 * z)
  have n0 := next 0
  have n1 := next 1
  have n2 := next 2
  have n3 := next 3
  have n4 := next 4
  norm_num only at n0 n1 n2 n3 n4
  simp only [one_mul, zero_mul, Complex.sin_zero, Complex.cos_zero, ← hsd, ← hcd, sub_zero] at n0 n1 n2 n3 n4
  have s2 : Complex.sin (2 * (2 * z)) = s * (2 * c) := by rw [n0.1]; ring
  have c2 : Complex.cos (2 * (2 * z)) = 2 * c ^ 2 - 1 := by rw [n0.2]; ring
  have s3 : Complex.sin (3 * (2 * z)) = s * (4 * c ^ 2 - 1) := by rw [n1.1, s2]; ring
  have c3 : Complex.cos (3 * (2 * z)) = 4 * c ^ 3 - 3 * c := by rw [n1.2, c2]; ring
  have s4 : Complex.sin (4 * (2 * z)) = s * (8 * c ^ 3 - 4 * c) := by rw [n2.1, s3, s2]; ring
  have c4 : Complex.cos (4 * (2 * z)) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by rw [n2.2, c3, c2]; ring
  have s5 : Complex.sin (5 * (2 * z)) = s * (16 * c ^ 4 - 12 * c ^ 2 + 1) := by rw [n3.1, s4, s3]; ring
  have c5 : Complex.cos (5 * (2 * z)) = 16 * c ^ 5 - 20 * c ^ 3 + 5 * c := by rw [n3.2, c4, c3]; ring
  have s6 : Complex.sin (6 * (2 * z)) = s * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c) := by rw [n4.1, s5, s4]; ring
  simp only [← hsd, ← hcd, s2, s3, s4, s5, s6, c2, c3, c4, c5] at a1 a2 a3 a4 a5 a6 hBs
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = F1 + F2 * (2 * c) + F3 * (4 * c ^ 2 - 1) + F4 * (8 * c ^ 3 - 4 * c) +
    F5 * (16 * c ^ 4 - 12 * c ^ 2 + 1) + F6 * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c) := ⟨_, rfl⟩
  have hBA : B = s * A := by rw [hBs, hA]; ring
  have htA : t = s * (2 * A) := by rw [ht, hBA]; ring
  have main : B + (G1 * (s * (1 - t ^ 2 / 2 + t ^ 4 / 24) + c * (t - t ^ 3 / 6 + t ^ 5 / 120)) +
      G2 * (s * (2 * c) * (1 - (2 * t) ^ 2 / 2 + (2 * t) ^ 4 / 24) + (2 * c ^ 2 - 1) * (2 * t - (2 * t) ^ 3 / 6)) +
      G3 * (s * (4 * c ^ 2 - 1) * (1 - (3 * t) ^ 2 / 2) + (4 * c ^ 3 - 3 * c) * (3 * t - (3 * t) ^ 3 / 6)) +
      G4 * (s * (8 * c ^ 3 - 4 * c) * (1 - (4 * t) ^ 2 / 2) + (8 * c ^ 4 - 8 * c ^ 2 + 1) * (4 * t)) +
      G5 * (s * (16 * c ^ 4 - 12 * c ^ 2 + 1) * 1 + (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) * (5 * t)) +
      G6 * (s * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c) * 1 + Complex.cos (6 * (2 * z)) * 0)) =
      s * leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c := by
    have e2 : t ^ 2 = (1 - c ^ 2) * (2 * A) ^ 2 := by rw [htA, ← hs2]; ring
    have e4 : t ^ 4 = ((1 - c ^ 2) * (2 * A) ^ 2) ^ 2 := by rw [← e2]; ring
    have e3 : t ^ 3 = s * (2 * A) * ((1 - c ^ 2) * (2 * A) ^ 2) := by rw [← e2, ← htA]; ring
    have e5 : t ^ 5 = s * (2 * A) * ((1 - c ^ 2) * (2 * A) ^ 2) ^ 2 := by rw [← e2, ← htA]; ring
    unfold leftC
    simp only [← hA]
    simp only [mul_pow _ t, e2, e3, e4, e5]
    rw [hBA, htA]
    ring
  have hl : ‖s * leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c‖ ≤ 381 * X ^ 7 := by
    rw [norm_mul]
    refine (mul_le_mul (hsd ▸ hs1) hL (norm_nonneg _) q0).trans_eq ?_
    rw [hXd, mul_pow]; ring
  have t1 : ∀ (G f k d : ℝ) (j m : ℕ), |G| ≤ f * |n| ^ (j + 1) → j + 1 + m = 7 → 0 < d → 0 ≤ k →
      |G| * (4 * (2 ^ j * q ^ (j + 1)) * ((k * (1083 / 1000 * X)) ^ m / d)) ≤ 4 * (f * 2 ^ j) * (k * (1083 / 1000)) ^ m / d * X ^ 7 := by
    intro G f k d j m h hm hd hk
    have h1 := mul_le_mul_of_nonneg_right (sc G f j j h rfl) (by positivity : 0 ≤ 4 * ((k * (1083 / 1000 * X)) ^ m / d))
    refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
    rw [← hm, pow_add X, show k * (1083 / 1000 * X) = k * (1083 / 1000) * X by ring, mul_pow _ X]; ring
  have b1 := t1 G1 (51 / 100) 1 (720) 0 6 g1 (by norm_num) (by norm_num) (by norm_num)
  have b2 := t1 G2 (3 / 100) 2 (120) 1 5 g2 (by norm_num) (by norm_num) (by norm_num)
  have b3 := t1 G3 (1 / 25) 3 (24) 2 4 g3 (by norm_num) (by norm_num) (by norm_num)
  have b4 := t1 G4 (3 / 100) 4 (6) 3 3 g4 (by norm_num) (by norm_num) (by norm_num)
  have b5 := t1 G5 (3 / 100) 5 (2) 4 2 g5 (by norm_num) (by norm_num) (by norm_num)
  have b6 := t1 G6 (1 / 25) 6 (1) 5 1 g6 (by norm_num) (by norm_num) (by norm_num)
  norm_num at b1 b2 b3 b4 b5 b6
  norm_num at a1 a2 a3 a4 a5 a6
  replace b1 := a1.trans b1
  replace b2 := a2.trans b2
  replace b3 := a3.trans b3
  replace b4 := a4.trans b4
  replace b5 := a5.trans b5
  replace b6 := a6.trans b6
  have add : ∀ (x y x' y' : ℂ) (p q : ℝ), ‖x - x'‖ ≤ p → ‖y - y'‖ ≤ q → ‖x + y - (x' + y')‖ ≤ p + q := by
    intro x y x' y' p q h h'
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add h h')
  have all := add _ _ _ _ _ _ (add _ _ _ _ _ _ (add _ _ _ _ _ _ (add _ _ _ _ _ _ (add _ _ _ _ _ _ b1 b2) b3) b4) b5) b6
  obtain ⟨cut, hcut⟩ : ∃ x, x = s * leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c - B := ⟨_, rfl⟩
  have fin : ∀ U V : ℂ, ‖U - V‖ ≤ 79 * X ^ 7 → B + V = s * leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c →
      ‖B + U‖ ≤ 460 * (|n| * q) ^ 7 := by
    intro U V h e
    rw [show B + U = (U - V) + (B + V) by ring, e]
    refine (norm_add_le _ _).trans ?_
    rw [← hXd]
    linarith
  refine fin _ _ (all.trans ?_) (by simpa only [mul_one, mul_zero, add_zero] using main)
  have := pow_nonneg X0 7
  linarith

end ProjModel.TmercWide
