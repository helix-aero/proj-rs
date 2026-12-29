import ProjProofs.LemmasA
import ProjProofs.Core.TmercMeridian

/-! # `tmerc` off the central meridian: the two Krüger series cancel in the complex plane, and the whole exact kernel
gives the point back. -/

namespace ProjModel.TmercOff

open Real LemmasB ProjModel.Gen ProjModel.Gen.projmath ProjModel.Gen.tmerc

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

private theorem evalC_bound (l : List (ℤ × ℕ × ℕ)) (r B : ℚ) (hr : 0 ≤ r) {n : ℝ} {c : ℂ} (hn : |n| ≤ r)
    (hc : ‖c‖ ≤ 103 / 100) (hd : ∀ t ∈ l, t.2.2 ≤ 30)
    (hb : (l.map fun t => |(t.1 : ℚ)| * r ^ t.2.1).sum ≤ B) : ‖evalC l n c‖ ≤ (103 / 100) ^ 30 * (B : ℝ) := by
  have key : ‖evalC l n c‖ ≤ (103 / 100) ^ 30 * ((l.map fun t => |(t.1 : ℚ)| * r ^ t.2.1).sum : ℚ) := by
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
        have h1 : ‖c‖ ^ t.2.2 ≤ (103 / 100 : ℝ) ^ 30 :=
          (pow_le_pow_left₀ (norm_nonneg _) hc _).trans (pow_le_pow_right₀ (by norm_num) (hd t (by simp)))
        calc |(t.1 : ℝ)| * |n| ^ t.2.1 * ‖c‖ ^ t.2.2 ≤ |(t.1 : ℝ)| * (r : ℝ) ^ t.2.1 * (103 / 100) ^ 30 := by gcongr
          _ = _ := by ring
      · have := ih (fun u hu => hd u (by simp [hu]))
        push_cast at this
        exact this
  exact key.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity))

/-- `left` of the two composed series, over `ℂ`. -/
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
/-- The cancellation up to `n⁶`, carried from the real line to the plane by analytic continuation. -/
private theorem leftC_eq (n : ℝ) (c : ℂ) : leftC (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800))))))) (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) (n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600)))) (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) (n ^ 6 * (212378941 / 319334400)) (n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800)))))))) (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) (n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 / 90720)))))) (n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) (n ^ 5 * ((-(4583 / 161280)) + n * (108847 / 3991680))) (n ^ 6 * (-(20648693 / 638668800))) c = (n : ℂ) ^ 7 * ((evalC transverse1 n c + evalC transverse2 n c + evalC transverse3 n c + evalC transverse4 n c + evalC transverse5 n c + evalC transverse6 n c + evalC transverse7 n c + evalC transverse8 n c + evalC transverse9 n c + evalC transverse10 n c + evalC transverse11 n c + evalC transverse12 n c + evalC transverse13 n c + evalC transverse14 n c + evalC transverse15 n c) / 29419250894357747169038898529566720000000000000) := by
  have h : (fun c => leftC (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800))))))) (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) (n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600)))) (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) (n ^ 6 * (212378941 / 319334400)) (n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800)))))))) (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) (n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 / 90720)))))) (n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) (n ^ 5 * ((-(4583 / 161280)) + n * (108847 / 3991680))) (n ^ 6 * (-(20648693 / 638668800))) c) = fun c => (n : ℂ) ^ 7 * ((evalC transverse1 n c + evalC transverse2 n c + evalC transverse3 n c + evalC transverse4 n c + evalC transverse5 n c + evalC transverse6 n c + evalC transverse7 n c + evalC transverse8 n c + evalC transverse9 n c + evalC transverse10 n c + evalC transverse11 n c + evalC transverse12 n c + evalC transverse13 n c + evalC transverse14 n c + evalC transverse15 n c) / 29419250894357747169038898529566720000000000000) := by
    refine AnalyticOnNhd.eq_of_frequently_eq (𝕜 := ℂ) (z₀ := 0) ?_ ?_ ?_
    · refine fun z _ => Differentiable.analyticAt ?_ z
      unfold leftC
      fun_prop
    · refine fun z _ => Differentiable.analyticAt ?_ z
      refine (differentiable_const _).mul (Differentiable.div_const ?_ _)
      exact (((((((((((((((evalC_diff transverse1 n).add (evalC_diff transverse2 n)).add (evalC_diff transverse3 n)).add (evalC_diff transverse4 n)).add (evalC_diff transverse5 n)).add (evalC_diff transverse6 n)).add (evalC_diff transverse7 n)).add (evalC_diff transverse8 n)).add (evalC_diff transverse9 n)).add (evalC_diff transverse10 n)).add (evalC_diff transverse11 n)).add (evalC_diff transverse12 n)).add (evalC_diff transverse13 n)).add (evalC_diff transverse14 n)).add (evalC_diff transverse15 n))
    · have hr : ∀ x : ℝ, leftC (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800))))))) (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) (n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600)))) (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) (n ^ 6 * (212378941 / 319334400)) (n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800)))))))) (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) (n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 / 90720)))))) (n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) (n ^ 5 * ((-(4583 / 161280)) + n * (108847 / 3991680))) (n ^ 6 * (-(20648693 / 638668800))) (x : ℂ) = (n : ℂ) ^ 7 * ((evalC transverse1 n (x : ℂ) + evalC transverse2 n (x : ℂ) + evalC transverse3 n (x : ℂ) + evalC transverse4 n (x : ℂ) + evalC transverse5 n (x : ℂ) + evalC transverse6 n (x : ℂ) + evalC transverse7 n (x : ℂ) + evalC transverse8 n (x : ℂ) + evalC transverse9 n (x : ℂ) + evalC transverse10 n (x : ℂ) + evalC transverse11 n (x : ℂ) + evalC transverse12 n (x : ℂ) + evalC transverse13 n (x : ℂ) + evalC transverse14 n (x : ℂ) + evalC transverse15 n (x : ℂ)) / 29419250894357747169038898529566720000000000000) := by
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

private theorem exp_rem (x C S : ℂ) (m : ℕ) (h : ‖x‖ / m.succ ≤ 1 / 2)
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

/-- One harmonic of the second series against its cut Taylor form. -/
private theorem harmonic (w x C S : ℂ) (m : ℕ) (hw : ‖Complex.sin w‖ ≤ 4 ∧ ‖Complex.cos w‖ ≤ 4)
    (h : ‖Complex.cos x - C‖ ≤ ‖x‖ ^ m / m.factorial * 2 ∧ ‖Complex.sin x - S‖ ≤ ‖x‖ ^ m / m.factorial * 2)
    (g r : ℝ) (hr : ‖x‖ ≤ r) :
    ‖(g : ℂ) * Complex.sin (w + x) - g * (Complex.sin w * C + Complex.cos w * S)‖ ≤
      |g| * (16 * (r ^ m / m.factorial)) := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have e : Complex.sin (w + x) - (Complex.sin w * C + Complex.cos w * S) =
      Complex.sin w * (Complex.cos x - C) + Complex.cos w * (Complex.sin x - S) := by rw [Complex.sin_add]; ring
  have hp : ‖x‖ ^ m / m.factorial ≤ r ^ m / m.factorial := by gcongr
  have h0 : 0 ≤ r ^ m / (m.factorial : ℝ) := le_trans (by positivity) hp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have a := mul_le_mul hw.1 (h.1.trans (mul_le_mul_of_nonneg_right hp two_pos.le)) (norm_nonneg _) (by norm_num)
  have b := mul_le_mul hw.2 (h.2.trans (mul_le_mul_of_nonneg_right hp two_pos.le)) (norm_nonneg _) (by norm_num)
  linarith

/-- `|sin|` and `|cos|` in a strip. -/
private theorem strip (w : ℂ) (y : ℝ) (h : |w.im| ≤ y) :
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

private theorem cosh_small : Real.cosh (1 / 5) ≤ 103 / 100 ∧ Real.cosh (6 / 5) ≤ 4 := by
  constructor
  · refine (Real.cosh_le_exp_half_sq _).trans ?_
    have := Real.abs_exp_sub_one_sub_id_le (x := (1 / 5 : ℝ) ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; norm_num)
    have := (abs_le.mp this).2
    norm_num at this ⊢; linarith
  · refine (Real.cosh_le_exp_half_sq _).trans ?_
    have h1 : Real.exp ((6 / 5 : ℝ) ^ 2 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    linarith [Real.exp_one_lt_three]

/-- The Krüger series of six terms at a complex point. -/
noncomputable def series (a : Array ℝ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * z)

set_option maxHeartbeats 4000000 in
/-- The forward series then the inverse one, in the strip `|Im z| ≤ 1/10`. -/
private theorem series_cancel {n : ℝ} (hn : |n| ≤ 1 / 100) (z : ℂ) (hz : |z.im| ≤ 1 / 10) (a u : Array ℝ)
    (ha : a = (auxlat_coeffs n .Conformal .Rectifying).getD default)
    (hu : u = (auxlat_coeffs n .Rectifying .Conformal).getD default) :
    ‖series a z + series u (z + series a z)‖ ≤ 3000 * |n| ^ 7 ∧ ‖series a z‖ ≤ 1 / 20 := by
  rw [chi_to_mu, Option.getD_some] at ha
  rw [mu_to_chi, Option.getD_some] at hu
  have f1 := coef_bound [(75600, 0, 0), (-100800, 1, 0), (47250, 2, 0), (34440, 3, 0), (-66675, 4, 0), (31564, 5, 0)] 151200 (by norm_num) ((51 / 100)) (by decide +kernel) hn (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800))))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f2 := coef_bound [(524160, 0, 0), (-1161216, 1, 0), (748608, 2, 0), (863232, 3, 0), (-1983433, 4, 0)] 1935360 (by norm_num) ((7 / 25)) (by decide +kernel) hn (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f3 := coef_bound [(184464, 0, 0), (-533952, 1, 0), (406647, 2, 0), (670412, 3, 0)] 725760 (by norm_num) ((27 / 100)) (by decide +kernel) hn (n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f4 := coef_bound [(2230245, 0, 0), (-7732800, 1, 0), (6601661, 2, 0)] 7257600 (by norm_num) ((8 / 25)) (by decide +kernel) hn (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600)))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f5 := coef_bound [(3438171, 0, 0), (-13675556, 1, 0)] 7983360 (by norm_num) ((9 / 20)) (by decide +kernel) hn (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f6 := coef_bound [(212378941, 0, 0)] 319334400 (by norm_num) ((67 / 100)) (by decide +kernel) hn (n ^ 6 * (212378941 / 319334400)) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g1 := coef_bound [(-1209600, 0, 0), (1612800, 1, 0), (-932400, 2, 0), (6720, 3, 0), (382725, 4, 0), (-384796, 5, 0)] 2419200 (by norm_num) ((51 / 100)) (by decide +kernel) hn (n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800)))))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g2 := coef_bound [(-80640, 0, 0), (-258048, 1, 0), (1174656, 2, 0), (-1695744, 3, 0), (1118711, 4, 0)] 3870720 (by norm_num) ((3 / 100)) (by decide +kernel) hn (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g3 := coef_bound [(-12852, 0, 0), (15984, 1, 0), (16929, 2, 0), (-22276, 3, 0)] 362880 (by norm_num) ((1 / 25)) (by decide +kernel) hn (n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 / 90720)))))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g4 := coef_bound [(-197865, 0, 0), (158400, 1, 0), (830251, 2, 0)] 7257600 (by norm_num) ((3 / 100)) (by decide +kernel) hn (n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g5 := coef_bound [(-453717, 0, 0), (435388, 1, 0)] 15966720 (by norm_num) ((3 / 100)) (by decide +kernel) hn (n ^ 5 * ((-(4583 / 161280)) + n * (108847 / 3991680))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g6 := coef_bound [(-20648693, 0, 0)] 638668800 (by norm_num) ((1 / 25)) (by decide +kernel) hn (n ^ 6 * (-(20648693 / 638668800))) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have a0 := abs_nonneg n
  have pw : ∀ k : ℕ, |n| ^ (k + 1) ≤ (1 / 100) ^ k * |n| := fun k => by
    rw [pow_succ]; gcongr
  have p2 : |n| ^ 2 ≤ 1 / 100 * |n| := (pw 1).trans_eq (by ring)
  have p3 : |n| ^ 3 ≤ 1 / 10000 * |n| := (pw 2).trans_eq (by ring)
  have p4 : |n| ^ 4 ≤ 1 / 1000000 * |n| := (pw 3).trans_eq (by ring)
  have p5 : |n| ^ 5 ≤ 1 / 100000000 * |n| := (pw 4).trans_eq (by ring)
  have p6 : |n| ^ 6 ≤ 1 / 10000000000 * |n| := (pw 5).trans_eq (by ring)
  push_cast at f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6
  have hn' : |n| ≤ ((1 / 100 : ℚ) : ℝ) := by push_cast; exact hn
  obtain ⟨c, hcd⟩ : ∃ c, c = Complex.cos (2 * z) := ⟨_, rfl⟩
  have i2 : |(2 * z).im| ≤ 1 / 5 := by
    rw [show (2 * z).im = 2 * z.im by simp, abs_mul, abs_two]; linarith
  have hc : ‖c‖ ≤ 103 / 100 := hcd ▸ (strip _ _ i2).2.trans cosh_small.1
  have hs1 : ‖Complex.sin (2 * z)‖ ≤ 103 / 100 := (strip _ _ i2).1.trans cosh_small.1
  have hw : ∀ k : ℝ, 0 ≤ k → k ≤ 6 →
      ‖Complex.sin ((k : ℂ) * (2 * z))‖ ≤ 4 ∧ ‖Complex.cos ((k : ℂ) * (2 * z))‖ ≤ 4 := by
    intro k h0 h6
    have : |((k : ℂ) * (2 * z)).im| ≤ 6 / 5 := by
      rw [show ((k : ℂ) * (2 * z)).im = k * (2 * z.im) by simp, abs_mul, abs_of_nonneg h0, abs_mul, abs_two]
      nlinarith [abs_nonneg z.im]
    exact ⟨(strip _ _ this).1.trans cosh_small.2, (strip _ _ this).2.trans cosh_small.2⟩
  obtain ⟨F1, hF1⟩ : ∃ x, x = n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800)))))) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ x, x = n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360)))))) := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ x, x = n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440)))) := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ x, x = n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600))) := ⟨_, rfl⟩
  obtain ⟨F5, hF5⟩ : ∃ x, x = n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840))) := ⟨_, rfl⟩
  obtain ⟨F6, hF6⟩ : ∃ x, x = n ^ 6 * (212378941 / 319334400) := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ x, x = n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800))))))) := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ x, x = n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720))))) := ⟨_, rfl⟩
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
  have l1 := evalC_bound transverse1 (1 / 100) (((3403 / 10)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l2 := evalC_bound transverse2 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l3 := evalC_bound transverse3 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l4 := evalC_bound transverse4 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l5 := evalC_bound transverse5 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l6 := evalC_bound transverse6 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l7 := evalC_bound transverse7 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l8 := evalC_bound transverse8 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l9 := evalC_bound transverse9 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l10 := evalC_bound transverse10 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l11 := evalC_bound transverse11 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l12 := evalC_bound transverse12 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l13 := evalC_bound transverse13 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l14 := evalC_bound transverse14 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have l15 := evalC_bound transverse15 (1 / 100) (((1 / 100)) * 29419250894357747169038898529566720000000000000) (by norm_num) hn' hc (by decide +kernel)
    (by decide +kernel)
  have hL : ‖leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c‖ ≤ 830 * |n| ^ 7 := by
    rw [lc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    refine (((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add l1 l2)) l3)) l4)) l5)) l6)) l7)) l8)) l9)) l10)) l11)) l12)) l13)) l14)) l15)).trans (show _ ≤ 830 * ((29419250894357747169038898529566720000000000000 : ℚ) : ℝ) by push_cast; norm_num)).trans_eq (by push_cast; rfl)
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
  have hB4 : ‖B‖ ≤ 4 * (|F1| + |F2| + |F3| + |F4| + |F5| + |F6|) := by
    have m : ∀ (y k : ℝ), 0 ≤ k → k ≤ 6 → ‖(y : ℂ) * Complex.sin ((k : ℂ) * (2 * z))‖ ≤ 4 * |y| := by
      intro y k h0 h6
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (hw k h0 h6).1 (abs_nonneg _)
    have m1 := m F1 1 (by norm_num) (by norm_num)
    have m2 := m F2 2 (by norm_num) (by norm_num)
    have m3 := m F3 3 (by norm_num) (by norm_num)
    have m4 := m F4 4 (by norm_num) (by norm_num)
    have m5 := m F5 5 (by norm_num) (by norm_num)
    have m6 := m F6 6 (by norm_num) (by norm_num)
    push_cast at m1 m2 m3 m4 m5 m6
    rw [one_mul] at m1
    rw [hB, sm a _ _ _ _ _ _ ha]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add m1 m2)) m3)) m4)) m5)) m6)).trans_eq (by ring)
  have hsumF : |F1| + |F2| + |F3| + |F4| + |F5| + |F6| ≤ 52 / 100 * |n| := by linarith [pow_one |n|]
  have hBn : ‖B‖ ≤ 208 / 100 * |n| := by linarith
  have hB20 : ‖B‖ ≤ 1 / 20 := by linarith
  refine ⟨?_, hB ▸ hB20⟩
  rw [← hB, sm u _ _ _ _ _ _ hu]
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * B := ⟨_, rfl⟩
  have htn : ‖t‖ ≤ 416 / 100 * |n| := by rw [ht, norm_mul, Complex.norm_two]; linarith
  have hk : ∀ k : ℝ, 0 ≤ k → ‖(k : ℂ) * t‖ ≤ k * (416 / 100 * |n|) := fun k h => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h]; gcongr
  have kb : ∀ (k : ℝ) (m : ℕ), 0 ≤ k → k ≤ 6 → 1 ≤ m → ‖(k : ℂ) * t‖ / m.succ ≤ 1 / 2 := by
    intro k m h0 h1 hm
    have h2 : (2 : ℝ) ≤ m.succ := by exact_mod_cast Nat.succ_le_succ hm
    have h3 : ‖(k : ℂ) * t‖ ≤ 1 := (hk k h0).trans (by nlinarith)
    rw [div_le_iff₀ (by linarith)]; linarith
  have r1 := exp_rem (((1 : ℝ) : ℂ) * t) (1 - (((1 : ℝ) : ℂ) * t) ^ 2 / 2 + (((1 : ℝ) : ℂ) * t) ^ 4 / 24)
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
  have r2 := exp_rem (((2 : ℝ) : ℂ) * t) (1 - (((2 : ℝ) : ℂ) * t) ^ 2 / 2 + (((2 : ℝ) : ℂ) * t) ^ 4 / 24)
    ((((2 : ℝ) : ℂ) * t) - (((2 : ℝ) : ℂ) * t) ^ 3 / 6) 5 (kb 2 5 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
  have r3 := exp_rem (((3 : ℝ) : ℂ) * t) (1 - (((3 : ℝ) : ℂ) * t) ^ 2 / 2)
    ((((3 : ℝ) : ℂ) * t) - (((3 : ℝ) : ℂ) * t) ^ 3 / 6) 4 (kb 3 4 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
  have r4 := exp_rem (((4 : ℝ) : ℂ) * t) (1 - (((4 : ℝ) : ℂ) * t) ^ 2 / 2) (((4 : ℝ) : ℂ) * t) 3
    (kb 4 3 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
    (by simp [Finset.sum_range_succ, Nat.factorial, mul_pow, pow_succ, Complex.I_mul_I]
        try ring_nf
        try simp [Complex.I_sq, pow_succ, Complex.I_mul_I]
        try ring)
  have r5 := exp_rem (((5 : ℝ) : ℂ) * t) 1 (((5 : ℝ) : ℂ) * t) 2 (kb 5 2 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ]
        try ring) (by simp [Finset.sum_range_succ]
                      try ring)
  have r6 := exp_rem (((6 : ℝ) : ℂ) * t) 1 0 1 (kb 6 1 (by norm_num) (by norm_num) (by norm_num))
    (by simp [Finset.sum_range_succ]) (by simp [Finset.sum_range_succ])
  have a1 := harmonic (((1 : ℝ) : ℂ) * (2 * z)) _ _ _ 6 (hw 1 (by norm_num) (by norm_num)) r1 G1 _ (hk 1 (by norm_num))
  have a2 := harmonic (((2 : ℝ) : ℂ) * (2 * z)) _ _ _ 5 (hw 2 (by norm_num) (by norm_num)) r2 G2 _ (hk 2 (by norm_num))
  have a3 := harmonic (((3 : ℝ) : ℂ) * (2 * z)) _ _ _ 4 (hw 3 (by norm_num) (by norm_num)) r3 G3 _ (hk 3 (by norm_num))
  have a4 := harmonic (((4 : ℝ) : ℂ) * (2 * z)) _ _ _ 3 (hw 4 (by norm_num) (by norm_num)) r4 G4 _ (hk 4 (by norm_num))
  have a5 := harmonic (((5 : ℝ) : ℂ) * (2 * z)) _ _ _ 2 (hw 5 (by norm_num) (by norm_num)) r5 G5 _ (hk 5 (by norm_num))
  have a6 := harmonic (((6 : ℝ) : ℂ) * (2 * z)) _ _ _ 1 (hw 6 (by norm_num) (by norm_num)) r6 G6 _ (hk 6 (by norm_num))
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
  -- multiple angles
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
  have hl : ‖s * leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c‖ ≤ 860 * |n| ^ 7 := by
    rw [norm_mul]
    refine (mul_le_mul (hsd ▸ hs1) hL (norm_nonneg _) (by norm_num)).trans ?_
    have := pow_nonneg a0 7
    linarith
  have q : ∀ (G : ℝ) (k : ℕ) (b r K : ℝ), |G| ≤ b * |n| ^ k → 0 ≤ r → r ^ (7 - k) = K * |n| ^ (7 - k) → k ≤ 7 →
      0 ≤ b → |G| * r ^ (7 - k) ≤ b * K * |n| ^ 7 := by
    intro G k b r K h hr e hk hb
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hr _)).trans_eq ?_
    rw [e, show |n| ^ 7 = |n| ^ k * |n| ^ (7 - k) by rw [← pow_add]; congr 1; omega]
    ring
  have q1 := q G1 1 (51 / 100) (416 / 100 * |n|) ((416 / 100) ^ 6) g1 (by positivity) (by rw [← mul_pow]) (by norm_num) (by norm_num)
  have q2 := q G2 2 (3 / 100) (2 * (416 / 100 * |n|)) ((832 / 100) ^ 5) g2 (by positivity) (by rw [← mul_pow]; ring) (by norm_num) (by norm_num)
  have q3 := q G3 3 (1 / 25) (3 * (416 / 100 * |n|)) ((1248 / 100) ^ 4) g3 (by positivity) (by rw [← mul_pow]; ring) (by norm_num) (by norm_num)
  have q4 := q G4 4 (3 / 100) (4 * (416 / 100 * |n|)) ((1664 / 100) ^ 3) g4 (by positivity) (by rw [← mul_pow]; ring) (by norm_num) (by norm_num)
  have q5 := q G5 5 (3 / 100) (5 * (416 / 100 * |n|)) ((208 / 10) ^ 2) g5 (by positivity) (by rw [← mul_pow]; ring) (by norm_num) (by norm_num)
  have q6 := q G6 6 (1 / 25) (6 * (416 / 100 * |n|)) ((2496 / 100) ^ 1) g6 (by positivity) (by rw [← mul_pow]; ring) (by norm_num) (by norm_num)
  simp only [show 7 - 1 = 6 from rfl, show 7 - 2 = 5 from rfl, show 7 - 3 = 4 from rfl, show 7 - 4 = 3 from rfl,
    show 7 - 5 = 2 from rfl, show 7 - 6 = 1 from rfl] at q1 q2 q3 q4 q5 q6
  have t1 : ∀ (G : ℝ) (p d K : ℝ), |G| * p ≤ K → 0 < d → |G| * (16 * (p / d)) ≤ 16 * K / d := by
    intro G p d K h hd
    rw [show |G| * (16 * (p / d)) = 16 * (|G| * p) / d by ring]
    gcongr
  have b1 := a1.trans (t1 _ _ _ _ q1 (by norm_num))
  have b2 := a2.trans (t1 _ _ _ _ q2 (by norm_num))
  have b3 := a3.trans (t1 _ _ _ _ q3 (by norm_num))
  have b4 := a4.trans (t1 _ _ _ _ q4 (by norm_num))
  have b5 := a5.trans (t1 _ _ _ _ q5 (by norm_num))
  have b6 := a6.trans (t1 _ _ _ _ q6 (by norm_num))
  have add : ∀ (x y x' y' : ℂ) (p q : ℝ), ‖x - x'‖ ≤ p → ‖y - y'‖ ≤ q → ‖x + y - (x' + y')‖ ≤ p + q := by
    intro x y x' y' p q h h'
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add h h')
  have all := add _ _ _ _ _ _ (add _ _ _ _ _ _ (add _ _ _ _ _ _ (add _ _ _ _ _ _ (add _ _ _ _ _ _ b1 b2) b3) b4) b5) b6
  obtain ⟨cut, hcut⟩ : ∃ x, x = s * leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c - B := ⟨_, rfl⟩
  have fin : ∀ X Y : ℂ, ‖X - Y‖ ≤ 1900 * |n| ^ 7 → B + Y = s * leftC F1 F2 F3 F4 F5 F6 G1 G2 G3 G4 G5 G6 c →
      ‖B + X‖ ≤ 3000 * |n| ^ 7 := by
    intro X Y h e
    rw [show B + X = (X - Y) + (B + Y) by ring, e]
    refine (norm_add_le _ _).trans ?_
    have := pow_nonneg a0 7
    linarith
  refine fin _ _ (all.trans ?_) main
  have := pow_nonneg a0 7
  norm_num [Nat.factorial]
  linarith

private noncomputable def asinhPoly (x : ℝ) : ℝ :=
  x + (-0.16666666666666666 : ℝ) * x ^ 3 + (0.075 : ℝ) * x ^ 5 + (-0.044642857142857144 : ℝ) * x ^ 7 + (0.030381944444444444 : ℝ) * x ^ 9 + (-0.022372159090909092 : ℝ) * x ^ 11 + (0.017352764423076924 : ℝ) * x ^ 13 + (-0.01396484375 : ℝ) * x ^ 15 + (0.011551800896139705 : ℝ) * x ^ 17 + (-0.009761609529194078 : ℝ) * x ^ 19

private noncomputable def asinhSlope (x : ℝ) : ℝ :=
  1 + (-0.16666666666666666 : ℝ) * (3 * x ^ 2) + (0.075 : ℝ) * (5 * x ^ 4) + (-0.044642857142857144 : ℝ) * (7 * x ^ 6) + (0.030381944444444444 : ℝ) * (9 * x ^ 8) + (-0.022372159090909092 : ℝ) * (11 * x ^ 10) + (0.017352764423076924 : ℝ) * (13 * x ^ 12) + (-0.01396484375 : ℝ) * (15 * x ^ 14) + (0.011551800896139705 : ℝ) * (17 * x ^ 16) + (-0.009761609529194078 : ℝ) * (19 * x ^ 18)

private theorem poly_abs (l : List (ℝ × ℕ)) (z : ℝ) (h0 : 0 ≤ z) (hz : z ≤ 1 / 100) :
    |(l.map fun t => t.1 * z ^ t.2).sum| ≤ (l.map fun t => |t.1| * (1 / 100) ^ t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    gcongr

private noncomputable def slopeRest : List (ℝ × ℕ) :=
  [((1 / 25000000000000000 : ℝ), 1),
    ((50000000000000001 / 2500000000000000000000000000000000 : ℝ), 2),
    ((-52499999999999999 / 2500000000000000000000000000000000 : ℝ), 3),
    ((-42187500000000001 / 3125000000000000000000000000000000 : ℝ), 4),
    ((-172265625000000003 / 6250000000000000000000000000000000 : ℝ), 5),
    ((204589843749999991 / 15625000000000000000000000000000000 : ℝ), 6),
    ((111755371093750001 / 7812500000000000000000000000000000 : ℝ), 7),
    ((-2123779296874999953 / 62500000000000000000000000000000000 : ℝ), 8),
    ((2877899169921874939 / 125000000000000000000000000000000000 : ℝ), 9),
    ((-44049263000488278687637329101562491 / 125000000000000000000000000000000000 : ℝ), 10),
    ((2002239227294921717939758300781259 / 12500000000000000000000000000000000 : ℝ), 11),
    ((-13765394687652587581481933593750009 / 125000000000000000000000000000000000 : ℝ), 12),
    ((2647191286087036175144195556640631 / 31250000000000000000000000000000000 : ℝ), 13),
    ((-1075421459972858389778137207031259 / 15625000000000000000000000000000000 : ℝ), 14),
    ((1445366442203521815802001953124991 / 25000000000000000000000000000000000 : ℝ), 15),
    ((-49684471450746062896179199218749343 / 1000000000000000000000000000000000000 : ℝ), 16),
    ((8684344589710235435980224609374937 / 200000000000000000000000000000000000 : ℝ), 17),
    ((-2402894824626855179891586303710951 / 62500000000000000000000000000000000 : ℝ), 18),
    ((8599834109190849780731201171875081 / 250000000000000000000000000000000000 : ℝ), 19)]

set_option maxHeartbeats 1000000 in
private theorem asinhSlope_close (x : ℝ) (hx : |x| ≤ 1 / 10) : |asinhSlope x - (√(1 + x ^ 2))⁻¹| ≤ 1 / 1000000000000000000 := by
  have hz : x ^ 2 ≤ 1 / 100 := by
    have := abs_le.mp hx; nlinarith
  have e : asinhSlope x ^ 2 * (1 + x ^ 2) - 1 = (slopeRest.map fun t => t.1 * (x ^ 2) ^ t.2).sum := by
    unfold slopeRest asinhSlope
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num only
    ring
  have b := poly_abs slopeRest (x ^ 2) (sq_nonneg x) hz
  rw [← e] at b
  have s : (slopeRest.map fun t => |t.1| * (1 / 100) ^ t.2).sum ≤ 1 / 1000000000000000000 := by
    unfold slopeRest
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [abs_of_pos, abs_of_neg]
  have pos : 0 ≤ asinhSlope x := by
    have h : ∀ k : ℕ, x ^ (2 * k) ≤ (1 / 100) ^ k := fun k => by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg x) hz k
    have n : ∀ k : ℕ, 0 ≤ x ^ (2 * k) := fun k => by rw [pow_mul]; positivity
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    have h9 := h 9
    have n2 := n 2
    have n4 := n 4
    have n6 := n 6
    have n8 := n 8
    unfold asinhSlope
    norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 n2 n4 n6 n8 ⊢
    linarith
  have r1 : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have r2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have f : asinhSlope x - (√(1 + x ^ 2))⁻¹ =
      (asinhSlope x ^ 2 * (1 + x ^ 2) - 1) / ((asinhSlope x * √(1 + x ^ 2) + 1) * √(1 + x ^ 2)) := by
    have : asinhSlope x * √(1 + x ^ 2) + 1 ≠ 0 := by positivity
    have : √(1 + x ^ 2) ≠ 0 := by positivity
    field_simp
    linear_combination (asinhSlope x ^ 2) * r2
  have d : 1 ≤ (asinhSlope x * √(1 + x ^ 2) + 1) * √(1 + x ^ 2) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (mul_nonneg pos (by positivity))) r1
  rw [f, abs_div, abs_of_pos (lt_of_lt_of_le one_pos d)]
  exact (div_le_self (abs_nonneg _) d).trans (b.trans s)

/-- `fmath::asinh` against `asinh`, series branch and library branch. -/
theorem asinh_close (t : ℝ) (ht : |t| ≤ 1 / 10) : |Gen.fmath.asinh t - arsinh t| ≤ 1 / 10000000000000000000 := by
  have hlim : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by show (0.1 : ℝ) = 1 / 10; norm_num
  unfold Gen.fmath.asinh
  rw [hlim]
  num_goal
  split
  swap
  · simp
  have e : ∀ x : ℝ, (x * (x * x)) * Gen.fmath.estrin9 (x * x) (Rs.slice (Gen.fmath.ASINH_SERIES (α := ℝ)) 0 9) + x =
      asinhPoly x := by
    intro x
    have s : Rs.slice (Gen.fmath.ASINH_SERIES (α := ℝ)) 0 9 = #[(-0.16666666666666666 : ℝ), (0.075 : ℝ), (-0.044642857142857144 : ℝ), (0.030381944444444444 : ℝ), (-0.022372159090909092 : ℝ), (0.017352764423076924 : ℝ), (-0.01396484375 : ℝ), (0.011551800896139705 : ℝ), (-0.009761609529194078 : ℝ)] := by
      unfold Gen.fmath.ASINH_SERIES
      rfl
    rw [s]
    unfold Gen.fmath.estrin9 asinhPoly
    simp [Rs.idx]
    norm_num
    ring
  rw [e]
  have d : ∀ x : ℝ, HasDerivAt (fun x => asinhPoly x - arsinh x) (asinhSlope x - (√(1 + x ^ 2))⁻¹) x := by
    intro x
    refine HasDerivAt.sub ?_ (Real.hasDerivAt_arsinh x)
    unfold asinhPoly asinhSlope
    repeat' apply HasDerivAt.add
    · exact hasDerivAt_id x
    all_goals
      refine HasDerivAt.const_mul _ ?_
      exact_mod_cast hasDerivAt_pow _ x
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => asinhPoly x - arsinh x)
    (f' := fun x => asinhSlope x - (√(1 + x ^ 2))⁻¹) (s := Set.Icc (-(1 / 10) : ℝ) (1 / 10))
    (C := 1 / 1000000000000000000) (x := 0) (y := t) (fun x _ => (d x).hasDerivWithinAt)
    (fun x hx => asinhSlope_close x (abs_le.mpr hx)) (convex_Icc _ _) (by constructor <;> norm_num) (abs_le.mp ht)
  have z : asinhPoly 0 - arsinh 0 = 0 := by unfold asinhPoly; simp
  simp only [z, sub_zero, Real.norm_eq_abs] at m
  refine m.trans ?_
  linarith

/-- `fmath::sinh` against `sinh`, series branch and library branch. -/
theorem sinh_close (x : ℝ) : |Gen.fmath.sinh x - Real.sinh x| ≤ 1 / 10000000000000000000 := by
  have hlim : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by show (0.1 : ℝ) = 1 / 10; norm_num
  unfold Gen.fmath.sinh
  rw [hlim]
  num_goal
  split
  swap
  · simp
  rename_i hx
  have e : (x * (x * x)) * Gen.fmath.estrin6 (x * x) (Rs.slice (Gen.fmath.SINH_COEFFS (α := ℝ)) 0 6) + x =
      x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040 + x ^ 9 / 362880 + x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
    have s : Rs.slice (Gen.fmath.SINH_COEFFS (α := ℝ)) 0 6 =
        #[1 / 6, 1 / 120, 1 / 5040, 1 / 362880, 1 / 39916800, 1 / 6227020800] := by
      have : Rs.slice (Gen.fmath.SINH_COEFFS (α := ℝ)) 0 6 = #[(1.0 : ℝ) / 6.0, (1.0 : ℝ) / 120.0, (1.0 : ℝ) / 5040.0,
          (1.0 : ℝ) / 362880.0, (1.0 : ℝ) / 39916800.0, (1.0 : ℝ) / 6227020800.0] := by
        unfold Gen.fmath.SINH_COEFFS
        rfl
      rw [this]; norm_num
    rw [s]
    unfold Gen.fmath.estrin6
    simp [Rs.idx]
    ring
  rw [e]
  have h1 : |x| ≤ 1 := by linarith
  have a := Real.exp_bound (x := x) h1 (n := 15) (by norm_num)
  have b := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 15) (by norm_num)
  rw [abs_neg] at b
  have p : |x| ^ 15 ≤ (1 / 10) ^ 15 := pow_le_pow_left₀ (abs_nonneg _) hx.le 15
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a b
  norm_num at a b p
  have a' := abs_le.mp a
  have b' := abs_le.mp b
  rw [abs_le, Real.sinh_eq]
  constructor <;> ring_nf at a' b' ⊢ <;> linarith [a'.1, a'.2, b'.1, b'.2]

/-- The argument moves by at most `3/2` of the relative change of the point. -/
private theorem arg_close (p q : ℂ) (hp : p ≠ 0) (ha : |Complex.arg p| ≤ 2) (e : ℝ) (h : ‖q - p‖ ≤ e * ‖p‖)
    (he : e ≤ 1 / 4) : |Complex.arg q - Complex.arg p| ≤ 3 / 2 * e := by
  have np : 0 < ‖p‖ := norm_pos_iff.mpr hp
  obtain ⟨w, hw⟩ : ∃ w, w = (q - p) / p := ⟨_, rfl⟩
  have nw : ‖w‖ ≤ e := by rw [hw, norm_div, div_le_iff₀ np]; exact h
  have q' : q = p * (1 + w) := by rw [hw]; field_simp; ring
  have w0 : (1 : ℂ) + w ≠ 0 := by
    intro h0
    have : ‖w‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  have l := Complex.norm_log_one_add_half_le_self (z := w) (by linarith)
  have aw : |Complex.arg (1 + w)| ≤ 3 / 2 * e := by
    rw [← Complex.log_im]
    exact (Complex.abs_im_le_norm _).trans (l.trans (by linarith))
  have s : Complex.arg p + Complex.arg (1 + w) ∈ Set.Ioc (-π) π := by
    have a := abs_le.mp ha
    have b := abs_le.mp aw
    have := Real.pi_gt_three
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  rw [q', Complex.arg_mul hp w0 s, add_sub_cancel_left]
  exact aw

/-- A gentle series moves a latitude by `1/40` at most, and its coefficients sum to as much. -/
private theorem gentle_small {f : Array ℝ} (h : Gentle f) :
    ∑ k ∈ Finset.range 6, |Rs.idx f k| ≤ 1 / 40 ∧ ∀ x : ℝ, |auxlat_convert x f - x| ≤ 1 / 40 := by
  have s : ∑ j ∈ Finset.range 6, |f.getD j default| ≤ 1 / 40 := by
    have := h.2
    rw [h.1] at this
    have le : ∑ j ∈ Finset.range 6, 2 * |f.getD j default| ≤
        ∑ j ∈ Finset.range 6, 2 * ((j : ℝ) + 1) * |f.getD j default| := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    rw [← Finset.mul_sum] at le
    linarith
  constructor
  · simpa only [Rs.idx, Int.toNat_natCast] using s
  · intro x
    rw [auxlat_eq x f h.fuel, add_sub_cancel_left, h.1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) s)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

/-- The inverse series does not feel an error of `1e-19` on the easting. -/
private theorem series_shift (u : Array ℝ) (hu : ∑ k ∈ Finset.range 6, |Rs.idx u k| ≤ 1 / 40) (w : ℂ) (e : ℝ)
    (hw : |w.im| ≤ 1 / 6) (he : |e| ≤ 1 / 10000000000000000000) :
    ‖series u (w + e * Complex.I) - series u w‖ ≤ 1 / 1000000000000000000 := by
  have c2 : Real.cosh 2 ≤ 8 := by
    refine (Real.cosh_le_exp_half_sq _).trans ?_
    rw [show (2 : ℝ) ^ 2 / 2 = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have term : ∀ k ∈ Finset.range 6, ‖((Rs.idx u k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * (w + e * Complex.I)) -
      ((Rs.idx u k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * w)‖ ≤ |Rs.idx u k| * (1 / 25000000000000000) := by
    intro k hk
    have k5 : ((k : ℝ) + 1) ≤ 6 := by
      have : k + 1 ≤ 6 := Finset.mem_range.mp hk
      exact_mod_cast this
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 2 * (k + 1) * w := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : ℂ, h = 2 * (k + 1) * (e * Complex.I) := ⟨_, rfl⟩
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 2 * ((k : ℂ) + 1) * (w + e * Complex.I) = a + h by rw [ha, hh]; ring, ← ha]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have ai : |a.im| ≤ 2 := by
      have : a.im = 2 * ((k : ℝ) + 1) * w.im := by rw [ha]; simp
      rw [this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))]
      nlinarith [abs_nonneg w.im]
    have nh : ‖h‖ ≤ 12 / 10000000000000000000 := by
      rw [hh, show 2 * ((k : ℂ) + 1) * (e * Complex.I) = ((2 * (k + 1) * e : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))]
      nlinarith [abs_nonneg e]
    have r := exp_rem h 1 h 2 (by norm_num; linarith [norm_nonneg h]) (by simp [Finset.sum_range_succ])
      (by simp [Finset.sum_range_succ]; try ring)
    have h2 : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith [norm_nonneg h]
    have c1 : ‖Complex.cos h - 1‖ ≤ ‖h‖ := by
      have := r.1; norm_num [Nat.factorial] at this; linarith
    have s1 : ‖Complex.sin h‖ ≤ 2 * ‖h‖ := by
      have := r.2; norm_num [Nat.factorial] at this
      have t := norm_sub_norm_le (Complex.sin h) h
      linarith
    have st := strip a 2 ai
    have e' : Complex.sin (a + h) - Complex.sin a =
        Complex.sin a * (Complex.cos h - 1) + Complex.cos a * Complex.sin h := by rw [Complex.sin_add]; ring
    rw [e']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have m1 := mul_le_mul (st.1.trans c2) (c1.trans nh) (norm_nonneg _) (by norm_num)
    have m2 := mul_le_mul (st.2.trans c2) (s1.trans (mul_le_mul_of_nonneg_left nh two_pos.le)) (norm_nonneg _)
      (by norm_num)
    linarith
  unfold series
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum term).trans ?_)
  rw [← Finset.sum_mul]
  linarith

private theorem sinh_lip (x y : ℝ) (hx : |x| ≤ 1 / 5) (hy : |y| ≤ 1 / 5) : |Real.sinh x - Real.sinh y| ≤ 2 * |x - y| := by
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sinh) (f' := Real.cosh)
    (s := Set.Icc (-(1 / 5) : ℝ) (1 / 5)) (C := 2) (x := y) (y := x)
    (fun z _ => (Real.hasDerivAt_sinh z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      have : Real.cosh z ≤ Real.cosh (1 / 5) := by
        rw [Real.cosh_le_cosh, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]; exact abs_le.mpr hz
      linarith [cosh_small.1])
    (convex_Icc _ _) (abs_le.mp hy) (abs_le.mp hx)
  simpa only [Real.norm_eq_abs] using m

set_option maxHeartbeats 2000000 in
/-- The exact (Poder and Engsager) kernel OFF the central meridian: within `0.09` rad (5.1°) of it, up to `1.5` rad of
latitude (86°), on every ellipsoid with `|n| ≤ 1/500`, the forward answers, the inverse answers on that answer, and
longitude and latitude come back to `1e-13` rad (below a micrometre on the Earth). -/
theorem exact_round_trip (ell : Gen.ellipsoid.Ellipsoid ℝ) (lam0 phi0 k0 x0 y0 : ℝ) (hk : k0 ≠ 0)
    (hn : |ell.n'| ≤ 1 / 500) (lam phi : ℝ) (hl : |lam| ≤ 9 / 100) (hp : |phi| ≤ 3 / 2) :
    ∃ x y lam' phi', Tmerc.fwd_unit (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) lam phi = .ok (x, y) ∧
      Tmerc.inv_unit (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) x y = .ok (lam', phi') ∧
      |lam' - lam| ≤ 1 / 10000000000000 ∧ |phi' - phi| ≤ 1 / 10000000000000 := by
  have hn1 : |ell.n'| ≤ 1 / 100 := hn.trans (by norm_num)
  obtain ⟨self, hself⟩ : ∃ s, s = Tmerc.from_radians ell lam0 phi0 k0 x0 y0 := ⟨_, rfl⟩
  rw [← hself]
  have ecbg : self.cbg = (auxlat_coeffs ell.n' .Geographic .Conformal).getD default := by rw [hself]; rfl
  have ecgb : self.cgb = (auxlat_coeffs ell.n' .Conformal .Geographic).getD default := by rw [hself]; rfl
  have egtu : self.gtu = (auxlat_coeffs ell.n' .Conformal .Rectifying).getD default := by rw [hself]; rfl
  have eutg : self.utg = (auxlat_coeffs ell.n' .Rectifying .Conformal).getD default := by rw [hself]; rfl
  have eqn : self.qn = k0 * rectifying_radius ell.n' := by rw [hself]; rfl
  have hq : self.qn ≠ 0 := by
    have : 0 < 1 + ell.n' := by linarith [(abs_le.mp hn).1]
    rw [eqn]
    refine mul_ne_zero hk ?_
    rw [rectifying_radius_eq]; positivity
  have gb : Gentle self.cbg := ecbg ▸ gentle_phi_to_chi hn1
  have gc : Gentle self.cgb := ecgb ▸ gentle_chi_to_phi hn1
  have gu : Gentle self.utg := eutg ▸ gentle_mu_to_chi hn1
  have hpi := Real.pi_gt_d4
  obtain ⟨β, hβ⟩ : ∃ β, β = auxlat_convert phi self.cbg := ⟨_, rfl⟩
  have bphi : |β - phi| ≤ 1 / 40 := hβ ▸ (gentle_small gb).2 phi
  have bβ : |β| ≤ 61 / 40 := by
    have := abs_add_le (β - phi) phi
    rw [sub_add_cancel] at this; linarith
  have cβ : 1 / 25 ≤ cos β := by
    have s : 1 / 25 ≤ sin (π / 2 - 61 / 40) := by
      have h1 : 0 < π / 2 - 61 / 40 := by linarith
      have h3 := Real.sin_gt_sub_cube h1
      have h4 : π / 2 - 61 / 40 ≤ 47 / 1000 := by linarith [Real.pi_lt_d4]
      have h5 : (π / 2 - 61 / 40) ^ 3 ≤ (47 / 1000) ^ 3 := pow_le_pow_left₀ h1.le h4 3
      linarith
    rw [Real.sin_pi_div_two_sub] at s
    rw [← Real.cos_abs β]
    refine s.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) bβ)
  have cl : 99 / 100 ≤ cos lam := by
    have := Real.one_sub_sq_div_two_le_cos (x := lam)
    have := abs_le.mp hl
    nlinarith
  have c0 : 0 < cos β * cos lam := mul_pos (by linarith) (by linarith)
  obtain ⟨R, hR⟩ : ∃ R, R = √(sin β ^ 2 + (cos β * cos lam) ^ 2) := ⟨_, rfl⟩
  have Rge : cos β * cos lam ≤ R := by
    rw [hR]; exact (Real.le_sqrt c0.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have R0 : 0 < R := lt_of_lt_of_le c0 Rge
  have R1 : R ≤ 1 := by
    rw [hR, Real.sqrt_le_one, mul_pow]
    nlinarith [sin_sq_add_cos_sq β, Real.cos_sq_le_one lam, sq_nonneg (cos β)]
  obtain ⟨t, ht⟩ : ∃ t, t = sin lam * cos β * (1 / R) := ⟨_, rfl⟩
  have bt : |t| ≤ 1 / 10 := by
    have s := (Real.abs_sin_le_abs (x := lam)).trans hl
    have : |t| = |sin lam| * cos β / R := by
      rw [ht, mul_one_div, abs_div, abs_mul, abs_of_pos R0, abs_of_pos (by linarith : 0 < cos β)]
    rw [this, div_le_iff₀ R0]
    have : cos β * (99 / 100) ≤ R := (mul_le_mul_of_nonneg_left cl (by linarith)).trans Rge
    nlinarith [abs_nonneg (sin lam)]
  obtain ⟨a, ha⟩ : ∃ a, a = arsinh t := ⟨_, rfl⟩
  have ba : |a| ≤ 1 / 10 := by
    have h := Real.self_le_sinh_iff.mpr (abs_nonneg a)
    rw [← Real.abs_sinh, ha, Real.sinh_arsinh, ← ha] at h
    exact h.trans bt
  obtain ⟨cn, hcn⟩ : ∃ c, c = Complex.arg ⟨cos β * cos lam, sin β⟩ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (cn : ℂ) + a * Complex.I := ⟨_, rfl⟩
  have zi : z.im = a := by rw [hz]; simp
  have zr : z.re = cn := by rw [hz]; simp
  have sc := series_cancel hn1 z (zi ▸ ba) self.gtu self.utg egtu eutg
  obtain ⟨d, hd⟩ : ∃ d, d = clenshaw_complex self.gtu (sin (2 * cn)) (cos (2 * cn)) (Real.sinh (2 * a))
      (Real.cosh (2 * a)) := ⟨_, rfl⟩
  have dS : (d.1 : ℂ) + d.2 * Complex.I = series self.gtu z := by
    rw [hd, clenshaw_complex_eq, hz]; rfl
  have d1 : d.1 = (series self.gtu z).re := by rw [← dS]; simp
  have d2 : d.2 = (series self.gtu z).im := by rw [← dS]; simp
  have bd2 : |d.2| ≤ 1 / 20 := by rw [d2]; exact (Complex.abs_im_le_norm _).trans sc.2
  obtain ⟨e1, he1⟩ : ∃ e, e = Gen.fmath.asinh t - a := ⟨_, rfl⟩
  have be1 : |e1| ≤ 1 / 10000000000000000000 := by rw [he1, ha]; exact asinh_close t bt
  obtain ⟨b, hb⟩ : ∃ b, b = Gen.fmath.asinh t + d.2 := ⟨_, rfl⟩
  have bb : |b| ≤ 16 / 100 := by
    have e : b = a + e1 + d.2 := by rw [hb, he1]; ring
    have h1 := abs_add_le (a + e1) d.2
    have h2 := abs_add_le a e1
    rw [e]; linarith
  have lim : |b| ≤ CE_LIMIT := by
    show |b| ≤ (2.623395162778 : ℝ)
    exact bb.trans (by norm_num)
  have fw := Tmerc.forward_eq self lam phi β cn t hβ hcn (by rw [ht, hR]) (hR ▸ R0) d (by rw [hd, ha])
  rw [← hb, ite_eq_left lim] at fw
  obtain ⟨u, hu⟩ : ∃ u, u = clenshaw_complex self.utg (sin (2 * (cn + d.1))) (cos (2 * (cn + d.1))) (Real.sinh (2 * b))
      (Real.cosh (2 * b)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = z + series self.gtu z := ⟨_, rfl⟩
  have wb : ((cn + d.1 : ℝ) : ℂ) + b * Complex.I = w + e1 * Complex.I := by
    rw [hw, ← dS, hz, hb, he1]; push_cast; ring
  have uS : (u.1 : ℂ) + u.2 * Complex.I = series self.utg (w + e1 * Complex.I) := by
    rw [hu, clenshaw_complex_eq, ← wb]; rfl
  have wi : |w.im| ≤ 1 / 6 := by
    have : w.im = a + d.2 := by rw [hw, Complex.add_im, zi, d2]
    rw [this]; exact (abs_add_le _ _).trans (by linarith)
  have shift := series_shift self.utg (gentle_small gu).1 w e1 wi be1
  have n7 : |ell.n'| ^ 7 ≤ (1 / 500) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) hn 7
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = (w + e1 * Complex.I) + series self.utg (w + e1 * Complex.I) - z := ⟨_, rfl⟩
  have bE : ‖E‖ ≤ 5 / 10000000000000000 := by
    have split : E = (series self.gtu z + series self.utg w) + e1 * Complex.I +
        (series self.utg (w + e1 * Complex.I) - series self.utg w) := by rw [hE, hw]; ring
    have h1 := sc.1
    rw [← hw] at h1
    have h2 : ‖(e1 : ℂ) * Complex.I‖ = |e1| := by simp
    rw [split]
    refine norm_add₃_le.trans ?_
    rw [h2]
    norm_num at n7
    linarith
  obtain ⟨cn2, hc2⟩ : ∃ c, c = cn + d.1 + u.1 := ⟨_, rfl⟩
  obtain ⟨ce2, hs2⟩ : ∃ c, c = b + u.2 := ⟨_, rfl⟩
  have Ev : E = ((cn2 - cn : ℝ) : ℂ) + ((ce2 - a : ℝ) : ℂ) * Complex.I := by
    rw [hE, ← uS, ← wb, hz, hc2, hs2]; push_cast; ring
  have bc : |cn2 - cn| ≤ 5 / 10000000000000000 := by
    have := (Complex.abs_re_le_norm E).trans bE
    rw [Ev] at this; simpa using this
  have bs : |ce2 - a| ≤ 5 / 10000000000000000 := by
    have := (Complex.abs_im_le_norm E).trans bE
    rw [Ev] at this; simpa using this
  have bce : |ce2| ≤ 1 / 5 := by
    have := abs_add_le (ce2 - a) a
    rw [sub_add_cancel] at this; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Gen.fmath.sinh ce2 := ⟨_, rfl⟩
  have bsin : |s - Real.sinh a| ≤ 11 / 10000000000000000 := by
    have h1 := sinh_close ce2
    rw [← hs] at h1
    have h2 := sinh_lip ce2 a bce (ba.trans (by norm_num))
    have := abs_sub_le s (Real.sinh ce2) (Real.sinh a)
    linarith
  have bcos : |cos cn2 - cos cn| ≤ 5 / 10000000000000000 := (Real.abs_cos_sub_cos_le _ _).trans bc
  have bsn : |sin cn2 - sin cn| ≤ 5 / 10000000000000000 := (Real.abs_sin_sub_sin_le _ _).trans bc
  -- the spherical part
  have hz0 : (⟨cos β * cos lam, sin β⟩ : ℂ) ≠ 0 := fun h => c0.ne' (congrArg Complex.re h)
  have hnorm : ‖(⟨cos β * cos lam, sin β⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, hR]; congr 1; ring
  have sn : sin cn = sin β / R := by rw [hcn, Complex.sin_arg, hnorm]
  have cs : cos cn = cos β * cos lam / R := by rw [hcn, Complex.cos_arg hz0, hnorm]
  have sh : Real.sinh a = cos β * sin lam / R := by rw [ha, Real.sinh_arsinh, ht]; ring
  obtain ⟨r, hr⟩ : ∃ r, r = cos β / R := ⟨_, rfl⟩
  have rge : 1 / 25 ≤ r := by
    rw [hr, le_div_iff₀ R0]; linarith
  have r0 : 0 < r := by linarith
  obtain ⟨p, hpd⟩ : ∃ p : ℂ, p = ⟨cos cn, Real.sinh a⟩ := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℂ, q = ⟨cos cn2, s⟩ := ⟨_, rfl⟩
  have pr : p = (r : ℂ) * (Complex.cos lam + Complex.sin lam * Complex.I) := by
    rw [hpd, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [cs, sh, hr, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have np : ‖p‖ = r := by
    rw [pr, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le, Complex.norm_cos_add_sin_mul_I, mul_one]
  have ap : Complex.arg p = lam := by
    have := abs_le.mp hl
    rw [pr]
    exact Complex.arg_mul_cos_add_sin_mul_I r0 ⟨by linarith, by linarith⟩
  have p0 : p ≠ 0 := norm_pos_iff.mp (np ▸ r0)
  have qp : ‖q - p‖ ≤ 16 / 10000000000000000 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hqd, hpd]
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  have lamc := arg_close p q p0 (by rw [ap]; exact hl.trans (by norm_num)) (4 / 100000000000000)
    (qp.trans (by rw [np]; linarith)) (by norm_num)
  rw [ap] at lamc
  have p2 : (⟨r, sin cn⟩ : ℂ) = ((1 / R : ℝ) : ℂ) * (Complex.cos β + Complex.sin β * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [sn, hr, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have iR : 1 ≤ 1 / R := by rw [le_div_iff₀ R0]; linarith
  have iR0 : 0 < 1 / R := by positivity
  have ap2 : Complex.arg ⟨r, sin cn⟩ = β := by
    have := abs_le.mp bβ
    rw [p2]
    exact Complex.arg_mul_cos_add_sin_mul_I iR0 ⟨by linarith, by linarith⟩
  have np2 : ‖(⟨r, sin cn⟩ : ℂ)‖ = 1 / R := by
    rw [p2, norm_mul, Complex.norm_real, Real.norm_of_nonneg iR0.le, Complex.norm_cos_add_sin_mul_I, mul_one]
  have p20 : (⟨r, sin cn⟩ : ℂ) ≠ 0 := norm_pos_iff.mp (np2 ▸ iR0)
  obtain ⟨q2, hq2⟩ : ∃ m : ℂ, m = ⟨‖q‖, sin cn2⟩ := ⟨_, rfl⟩
  have qp2 : ‖q2 - ⟨r, sin cn⟩‖ ≤ 21 / 10000000000000000 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hq2]
    simp only [Complex.sub_re, Complex.sub_im]
    have := (abs_norm_sub_norm_le q p).trans qp
    rw [np] at this
    linarith
  have phic := arg_close _ q2 p20 (by rw [ap2]; exact bβ.trans (by norm_num)) (21 / 10000000000000000)
    (qp2.trans (by rw [np2]; exact le_mul_of_one_le_right (by norm_num) iR)) (by norm_num)
  rw [ap2] at phic
  obtain ⟨g, hg⟩ : ∃ g, g = Complex.arg q2 := ⟨_, rfl⟩
  rw [← hg] at phic
  have q20 : q2 ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, np2] at qp2
    linarith
  have nq2 : ‖q2‖ = √(sin cn2 ^ 2 + ‖q‖ ^ 2) := by
    rw [hq2, Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have nq : √(s ^ 2 + cos cn2 ^ 2) = ‖q‖ := by
    rw [hqd, Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have sg : sin g = sin cn2 / √(sin cn2 ^ 2 + ‖q‖ ^ 2) := by rw [hg, Complex.sin_arg, nq2, hq2]
  have cg : cos g = ‖q‖ / √(sin cn2 ^ 2 + ‖q‖ ^ 2) := by rw [hg, Complex.cos_arg q20, nq2, hq2]
  refine ⟨_, _, Complex.arg q, auxlat_convert g self.cgb, fw, ?_, lamc.trans (by norm_num), ?_⟩
  · unfold Tmerc.inv_unit
    num_goal
    have x1 : (self.qn * (cn + d.1) + self.zb - self.zb) / self.qn = cn + d.1 := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hq]
    have x2 : self.qn * b / self.qn = b := mul_div_cancel_left₀ _ hq
    have e1' : (1 : ℝ) / 2 * Real.exp (2 * b) - 1 / 2 / Real.exp (2 * b) = Real.sinh (2 * b) := by
      rw [Real.sinh_eq, Real.exp_neg]; ring
    have e2' : (1 : ℝ) / 2 * Real.exp (2 * b) + 1 / 2 / Real.exp (2 * b) = Real.cosh (2 * b) := by
      rw [Real.cosh_eq, Real.exp_neg]; ring
    simp only [x1, x2, ite_eq_right (not_lt.mpr lim), e1', e2', ← hu, ← hc2, ← hs2, ← hs, fmath_hypot, nq]
    have a1 : Complex.arg ⟨cos cn2, s⟩ = Complex.arg q := by rw [hqd]
    have a2 : Complex.arg ⟨‖q‖, sin cn2⟩ = g := by rw [hg, hq2]
    rw [a1, a2]
    unfold auxlat_convert
    num_goal
    rw [← sg, ← cg]
  · have r1 := conformal_round_trip hn1 phi
    rw [phi_to_chi, chi_to_phi] at r1
    simp only [Option.map_some, Option.getD_some] at r1
    have ec := ecbg
    have eg := ecgb
    rw [phi_to_chi, Option.getD_some] at ec
    rw [chi_to_phi, Option.getD_some] at eg
    rw [← ec, ← eg, ← hβ] at r1
    have sl := gc.slope g β
    have h1 := abs_sub_abs_le_abs_sub (auxlat_convert g self.cgb - auxlat_convert β self.cgb) (g - β)
    have h2 := abs_sub_le (auxlat_convert g self.cgb) (auxlat_convert β self.cgb) phi
    norm_num at n7 phic
    linarith

end ProjModel.TmercOff

namespace ProjModel.TmercOff

open Real ProjModel ProjModel.Gen ProjModel.Gen.tmerc

/-- What a user calls: `+proj=utm` on an ellipsoid. Within `5°` of the zone's central meridian and up to `85°` of
latitude, forward then inverse (both of the public functions, degrees and metres) gives the point back to `1e-11°`. -/
theorem utm_round_trip (ell : Gen.ellipsoid.Ellipsoid ℝ) (hn : |ell.n'| ≤ 1 / 500) (ha : ell.ra' * ell.a' = 1)
    (zone : UtmZone) (h : Hemisphere) (lon lat : ℝ) (hlon : |lon| ≤ 179) (hz : |lon - (6 * zone.f0 - 183)| ≤ 5)
    (hlat : |lat| ≤ 85) :
    ∃ t xy g, Tmerc.utm zone h ell = .ok t ∧ Tmerc.forward t lon lat = .ok xy ∧ Tmerc.inverse t xy = .ok g ∧
      |g.lon_deg - lon| ≤ 1 / 100000000000 ∧ |g.lat_deg - lat| ≤ 1 / 100000000000 := by
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have trad : ∀ d : ℝ, Rs.toRadians d = d * (π / 180) := by
    intro d; unfold Rs.toRadians; num_goal; norm_num
  have tdeg : ∀ d : ℝ, Rs.toDegrees d = d * (180 / π) := by
    intro d; unfold Rs.toDegrees; num_goal; norm_num
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℝ, Tmerc.utm zone h ell = .ok (Tmerc.from_radians ell (utm_central_meridian zone)
      0.0 0.9996 500000.0 y0) := ⟨_, rfl⟩
  obtain ⟨lam0, hl0⟩ : ∃ l : ℝ, l = utm_central_meridian zone := ⟨_, rfl⟩
  rw [← hl0] at hy0
  have el0 : lam0 = (6 * zone.f0 - 183) * (π / 180) := hl0.trans (utm_meridian zone)
  obtain ⟨tm, htm⟩ : ∃ s, s = Tmerc.from_radians ell lam0 0.0 0.9996 500000.0 y0 := ⟨_, rfl⟩
  rw [← htm] at hy0
  obtain ⟨lr, hlr⟩ : ∃ x, x = Rs.toRadians lon := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ x, x = Rs.toRadians lat := ⟨_, rfl⟩
  have d : ∀ x c : ℝ, |x| ≤ c → |x * (π / 180)| ≤ c * (π / 180) := by
    intro x c hx
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 180)]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have blr : |lr| ≤ 179 * (π / 180) := by rw [hlr, trad]; exact d _ _ hlon
  obtain ⟨lam, hlam⟩ : ∃ x, x = lr - lam0 := ⟨_, rfl⟩
  have blam : |lam| ≤ 9 / 100 := by
    have e : lam = (lon - (6 * zone.f0 - 183)) * (π / 180) := by rw [hlam, hlr, trad, el0]; ring
    rw [e]; exact (d _ _ hz).trans (by linarith)
  have bpr : |pr| ≤ 3 / 2 := by
    rw [hpr, trad]; exact (d _ _ hlat).trans (by linarith)
  have ek : (0.9996 : ℝ) ≠ 0 := by norm_num
  obtain ⟨x, y, lam', phi', f1, f2, e1, e2⟩ :=
    exact_round_trip ell lam0 0.0 0.9996 500000.0 y0 ek hn lam pr blam bpr
  rw [← htm] at f1 f2
  have alr : Gen.angle.adjlon lr = lr := LemmasB.adjlon_id (blr.trans (by linarith))
  have alam : Gen.angle.adjlon lam = lam := LemmasB.adjlon_id (blam.trans (by linarith))
  have tl : tm.lam0 = lam0 := by rw [htm]; rfl
  have ta : tm.a = ell.a' := by rw [htm]; rfl
  have tr : tm.ra = ell.ra' := by rw [htm]; rfl
  have fw : Tmerc.forward tm lon lat = .ok { east := tm.a * x + tm.x0, north := tm.a * y + tm.y0 } := by
    unfold Tmerc.forward Tmerc.forward_rad
    num_goal
    rw [← hlr, ← hpr]
    have hb : ¬ (π / 2 + 1.0e-12 < |pr|) := by
      rw [not_lt]
      have : (0 : ℝ) ≤ 1.0e-12 := by norm_num
      linarith
    have cl : Rs.clampF pr (-(π / 2)) (π / 2) = pr := LotA.clampF_eq (bpr.trans (by linarith))
    simp only [hb, ite_false, cl, alr, tl, ← hlam, alam, f1]
  have inv : Tmerc.inverse tm { east := tm.a * x + tm.x0, north := tm.a * y + tm.y0 } =
      .ok { lon_deg := Rs.toDegrees (Gen.angle.adjlon (lam' + lam0)), lat_deg := Rs.toDegrees phi' } := by
    unfold Tmerc.inverse Gen.coord.Projected.is_finite
    num_goal
    have u : ∀ v : ℝ, (tm.a * v) * tm.ra = v := by
      intro v
      rw [ta, tr, mul_comm, ← mul_assoc, ha, one_mul]
    simp only [add_sub_cancel_right, u, f2, tl]
    simp [bind, Except.bind, pure, Except.pure]
  have es : lam' + lam0 = lr + (lam' - lam) := by rw [hlam]; ring
  have al : Gen.angle.adjlon (lam' + lam0) = lr + (lam' - lam) := by
    rw [es]
    refine LemmasB.adjlon_id ((abs_add_le _ _).trans ?_)
    linarith
  have out : ∀ u v w : ℝ, |u - v| ≤ 1 / 10000000000000 → v = w * (π / 180) →
      |Rs.toDegrees u - w| ≤ 1 / 100000000000 := by
    intro u v w h hv
    have e : Rs.toDegrees u - w = (u - v) * (180 / π) := by
      rw [tdeg, hv]; field_simp
    have k : |180 / π| ≤ 100 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ pi_pos]; linarith
    rw [e, abs_mul]
    exact (mul_le_mul h k (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨tm, _, _, hy0, fw, inv, ?_, ?_⟩
  · refine out _ lr lon ?_ (by rw [hlr, trad])
    rw [al, add_sub_cancel_left]; exact e1
  · exact out _ pr lat e2 (by rw [hpr, trad])

end ProjModel.TmercOff
