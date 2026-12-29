import ProjProofs.Core.GeodMoreArc
import ProjProofs.Core.Geodesic
import ProjProofs.Core.GeodSeries

/-! # `geodesic`: the inverse problem between two points of a sphere off one meridian -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic.JoinJ1

open LotC ProjModel.Gen.geodesic ProjModel.Gen.geodesic.MoreG3b

private theorem z7 : Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := rfl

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

private theorem outmask_eq : Rs.bitAnd (GEOD_DISTANCE (α := ℝ)) (OUT_ALL (α := ℝ)) = 1024 := by
  show Rs.bitAnd (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) 32640 = 1024
  decide

private theorem no_scale : Rs.bitAnd 1024 (GEOD_GEODESICSCALE (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2)) = 0
  decide

private theorem no_area : Rs.bitAnd 1024 (GEOD_AREA (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.shl 1 14) (Rs.shl 1 4)) = 0
  decide

private theorem no_redl : Rs.bitAnd 1024 (GEOD_REDUCEDLENGTH (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2)) = 0
  decide

private theorem has_dist : Rs.bitAnd 1024 (GEOD_DISTANCE (α := ℝ)) ≠ 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) ≠ 0
  decide

private theorem run_first {σ : Type} (init : σ) (f : ℕ → σ → Id (ForInStep σ)) (v : σ) (h : ∀ i, f i init = ForInStep.done v) :
    Id.run (forIn [0:Rs.loopFuel] init f) = v := by
  refine while_inv Rs.loopFuel init f (fun s => s = init) (fun s => s = v) (fun _ => 0) rfl
    (by simp [Rs.loopFuel]) ?_
  rintro i s rfl
  refine Or.inl ⟨v, ?_, rfl⟩
  exact h i

private theorem loop1 {σ : Type} (init : σ) (f : ℕ → σ → Id (ForInStep σ)) (v : σ)
    (h : ∀ i, f i init = ForInStep.done v) : (forIn [:Rs.loopFuel] init f : Id σ) = v :=
  run_first init f v h

attribute [local irreducible] Geodesic.lambda12 Geodesic.lengths Geodesic.inverse_start in
set_option maxHeartbeats 4000000 in
/-- **`inverse` between two points of a sphere**: the distance is the radius times the great circle arc. -/
theorem inverse_solution_sphere (g : Geodesic ℝ) (a lat1 lon1 lat2 lon2 d : ℝ) (hg : Sphere g a) (hn : g.n = 0)
    (h1 : OffPole lat1) (h2 : OffPole lat2) (hne : ¬ (lat1 = 0 ∧ lat2 = 0))
    (hd : (ang_diff lon1 lon2).1 = d) (d0 : d ≠ 0) (d1 : |d| < 180) :
    let φ1 := lat1 * (Real.pi / 180)
    let φ2 := lat2 * (Real.pi / 180)
    (g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))).s12 =
      a * Real.arccos (Real.sin φ1 * Real.sin φ2 + Real.cos φ1 * Real.cos φ2 * Real.cos (d * (Real.pi / 180))) := by
  intro φ1 φ2
  obtain ⟨hf, hf1, hep, hb⟩ := hg
  have ad : ang_diff lon1 lon2 = (d, 0) := Prod.ext hd (ang_diff_spec lon1 lon2).2.2
  have hp := Real.pi_pos
  have dg0 : (0 : ℝ) < Real.pi / 180 := by positivity
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact Real.sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  -- the canonical pair: the latitude farther from the equator first, made negative
  obtain ⟨L, S, hL, hS, hsw⟩ : ∃ L S : ℝ, (L = if |lat1| < |lat2| then lat2 else lat1) ∧
      (S = if |lat1| < |lat2| then lat1 else lat2) ∧ |S| ≤ |L| := by
    refine ⟨_, _, rfl, rfl, ?_⟩
    split_ifs with c
    · exact c.le
    · exact not_lt.mp c
  obtain ⟨ls, hls⟩ : ∃ ls : ℝ, ls = if L < 0 then 1 else -1 := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, p = L * ls := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = S * ls := ⟨_, rfl⟩
  have lsa : |ls| = 1 := by rw [hls]; split_ifs <;> norm_num
  have lsq : ls * ls = 1 := by rw [hls]; split_ifs <;> norm_num
  have pa : p = -|L| := by
    rw [ep, hls]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have offL : OffPole L := by rw [hL]; split_ifs <;> assumption
  have offS : OffPole S := by rw [hS]; split_ifs <;> assumption
  have L0 : L ≠ 0 := by
    intro c
    have s0 : S = 0 := abs_eq_zero.mp (le_antisymm (by rw [c, abs_zero] at hsw; exact hsw) (abs_nonneg _))
    rw [hL] at c; rw [hS] at s0
    split_ifs at c s0 with w
    · exact hne ⟨s0, c⟩
    · exact hne ⟨c, s0⟩
  obtain ⟨P, eP⟩ : ∃ P, P = p * (Real.pi / 180) := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = q * (Real.pi / 180) := ⟨_, rfl⟩
  obtain ⟨lam, el⟩ : ∃ lam, lam = |d| * (Real.pi / 180) := ⟨_, rfl⟩
  have cosls (x : ℝ) : Real.cos (x * ls * (Real.pi / 180)) = Real.cos (x * (Real.pi / 180)) := by
    rw [← Real.cos_abs, ← Real.cos_abs (x * (Real.pi / 180)), abs_mul, abs_mul, abs_mul, lsa, mul_one]
  have cP : Real.cos P = Real.cos (L * (Real.pi / 180)) := by rw [eP, ep, cosls]
  have cQ : Real.cos Q = Real.cos (S * (Real.pi / 180)) := by rw [eQ, eq, cosls]
  have cP0 : 0 < Real.cos P := by rw [cP]; exact lt_of_lt_of_le t0 offL.2
  have cQ0 : 0 < Real.cos Q := by rw [cQ]; exact lt_of_lt_of_le t0 offS.2
  have mP : max (tiny : ℝ) (Real.cos P) = Real.cos P := max_eq_right (by rw [cP]; exact offL.2)
  have mQ : max (tiny : ℝ) (Real.cos Q) = Real.cos Q := max_eq_right (by rw [cQ]; exact offS.2)
  have sP : Real.sin P < 0 := by
    have a1 : |L| * (Real.pi / 180) < Real.pi := by nlinarith [offL.1]
    have a0 : 0 < |L| * (Real.pi / 180) := mul_pos (abs_pos.mpr L0) dg0
    rw [eP, pa, neg_mul, Real.sin_neg]
    have := Real.sin_pos_of_pos_of_lt_pi a0 a1
    linarith
  have absS : |Real.sin Q| ≤ -Real.sin P := by
    have hq : |Q| ≤ |L| * (Real.pi / 180) := by
      rw [eQ, eq, abs_mul, abs_mul, lsa, mul_one, abs_of_pos dg0]
      exact mul_le_mul_of_nonneg_right hsw dg0.le
    have half : |L| * (Real.pi / 180) ≤ Real.pi / 2 := by nlinarith [offL.1]
    obtain ⟨b1, b2⟩ := abs_le.mp hq
    have u : Real.sin Q ≤ Real.sin (|L| * (Real.pi / 180)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) half b2
    have v : Real.sin (-(|L| * (Real.pi / 180))) ≤ Real.sin Q :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) b1
    rw [eP, pa, neg_mul, Real.sin_neg, neg_neg]
    rw [Real.sin_neg] at v
    exact abs_le.mpr ⟨v, u⟩
  have lam0 : 0 < lam := by rw [el]; exact mul_pos (abs_pos.mpr d0) dg0
  have lampi : lam < Real.pi := by rw [el]; nlinarith
  have sl0 : 0 < Real.sin lam := Real.sin_pos_of_pos_of_lt_pi lam0 lampi
  have uP := Real.sin_sq_add_cos_sq P
  have uQ := Real.sin_sq_add_cos_sq Q
  have ul := Real.sin_sq_add_cos_sq lam
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = Real.sin P * Real.sin Q + Real.cos P * Real.cos Q * Real.cos lam := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ h, h = √((Real.cos Q * Real.sin lam) ^ 2 +
      (Real.cos P * Real.sin Q - Real.sin P * Real.cos Q * Real.cos lam) ^ 2) := ⟨_, rfl⟩
  have h0 : 0 < h := by
    rw [eh]; refine Real.sqrt_pos.mpr ?_
    have := sq_pos_of_ne_zero (mul_pos cQ0 sl0).ne'
    positivity
  have hsq : h ^ 2 = (Real.cos Q * Real.sin lam) ^ 2 +
      (Real.cos P * Real.sin Q - Real.sin P * Real.cos Q * Real.cos lam) ^ 2 := by
    rw [eh]; exact Real.sq_sqrt (by positivity)
  have hz : h ^ 2 + Z ^ 2 = 1 := by
    rw [hsq, eZ]
    linear_combination (Real.cos Q ^ 2) * ul + (Real.sin Q ^ 2 + Real.cos Q ^ 2 * Real.cos lam ^ 2) * uP + uQ
  have argZ : Complex.arg ⟨Z, h⟩ = Real.arccos Z := by
    have z1 : -1 ≤ Z ∧ Z ≤ 1 := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg h]))
    have hs : h = √(1 - Z ^ 2) := by rw [show 1 - Z ^ 2 = h ^ 2 by linarith, Real.sqrt_sq h0.le]
    have e : (⟨Z, h⟩ : ℂ) = Complex.cos (Real.arccos Z) + Complex.sin (Real.arccos Z) * Complex.I := by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im, Real.cos_arccos z1.1 z1.2, Real.sin_arccos, hs]
    rw [e, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.arccos_nonneg Z], Real.arccos_le_pi Z⟩]
  have goalZ : Real.sin φ1 * Real.sin φ2 + Real.cos φ1 * Real.cos φ2 * Real.cos (d * (Real.pi / 180)) = Z := by
    have cd : Real.cos (d * (Real.pi / 180)) = Real.cos lam := by
      rw [el, ← Real.cos_abs, abs_mul, abs_of_pos dg0]
    have ss : Real.sin P * Real.sin Q = Real.sin (L * (Real.pi / 180)) * Real.sin (S * (Real.pi / 180)) := by
      rw [eP, eQ, ep, eq, hls]
      split_ifs
      · simp
      · simp [Real.sin_neg]
    rw [eZ, ss, cP, cQ, cd, hL, hS]
    simp only [φ1, φ2]
    split_ifs <;> ring
  rw [goalZ, ← argZ]
  have pP : sincosdx p = (Real.sin P, Real.cos P) := by rw [sincosdx_eq, eP]
  have pQ : sincosdx q = (Real.sin Q, Real.cos Q) := by rw [sincosdx_eq, eQ]
  have nP : norm2 (Real.sin P) (Real.cos P) = (Real.sin P, Real.cos P) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, uP, Real.sqrt_one, div_one]
  have nQ : norm2 (Real.sin Q) (Real.cos Q) = (Real.sin Q, Real.cos Q) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, uQ, Real.sqrt_one, div_one]
  have adj1 : Real.cos Q = Real.cos P → (if Real.sin Q < 0 then -|Real.sin P| else |Real.sin P|) = Real.sin Q := by
    intro c
    have e : |Real.sin Q| = |Real.sin P| := (sq_eq_sq_iff_abs_eq_abs _ _).mp (by rw [c] at uQ; linarith)
    rw [← e]; split_ifs with w
    · rw [abs_of_neg w, neg_neg]
    · rw [abs_of_nonneg (not_lt.mp w)]
  have adj2 : |Real.sin Q| = -Real.sin P → Real.cos P = Real.cos Q := by
    intro c
    have b : Real.sin Q ^ 2 = Real.sin P ^ 2 := by rw [← sq_abs, c]; ring
    exact (pow_left_inj₀ cP0.le cQ0.le two_ne_zero).mp (by linarith)
  have isNeg (x : ℝ) : Num.isSignNegative x = decide (x < 0) := rfl
  have sign : (if L < 0 then (1 : ℝ) else -1) = ls := hls.symm
  have lf1 : lat_fix lat1 = lat1 := lat_fix_abs lat1 h1.1
  have lf2 : lat_fix lat2 = lat2 := lat_fix_abs lat2 h2.1
  have q90 : (QD : ℝ) = 90 := by simp [QD]; norm_num
  have dg : (DEGREE : ℝ) = Real.pi / 180 := by simp [DEGREE, HD]; norm_num
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have c0 : ¬ (0 : ℝ) < 0 := lt_irrefl _
  have c5 : ¬ (1 : ℝ) < 0 := by norm_num
  have m1 : (-1 : ℝ) < 0 := by norm_num
  have sc : sincosde |d| 0 = (Real.sin lam, Real.cos lam) := by rw [sincosde_eq, add_zero, el]
  have pL : ¬ p = -90 := by
    intro c
    have : |L| = 90 := by rw [pa] at c; linarith
    have z : Real.cos (L * (Real.pi / 180)) = 0 := by
      rw [← Real.cos_abs, abs_mul, this, abs_of_pos dg0, show (90 : ℝ) * (Real.pi / 180) = Real.pi / 2 by ring,
        Real.cos_pi_div_two]
    rw [← cP] at z; exact cP0.ne' z
  have m3 : Rs.bitOr (WANT_S12B (α := ℝ)) (WANT_M12B (α := ℝ)) = 3 := by
    show Rs.bitOr 1 2 = 3; decide
  have dn (x : ℝ) : √(1 + 0 * x) = 1 := by simp
  have ab : d * (if d < 0 then -1 else 1) = |d| := by
    split_ifs with w
    · rw [abs_of_neg w]; ring
    · rw [abs_of_nonneg (not_lt.mp w)]; ring
  have sne : ¬ Real.sin lam = 0 := sl0.ne'
  have sPne : ¬ Real.sin P = 0 := sP.ne
  have adjust : ∀ {β : Type} (k : ℝ → ℝ → β), (if Real.cos P < -Real.sin P then
        (if Real.cos Q = Real.cos P then k (if Real.sin Q < 0 then -|Real.sin P| else |Real.sin P|) (Real.cos Q)
          else k (Real.sin Q) (Real.cos Q))
        else (if |Real.sin Q| = -Real.sin P then k (Real.sin Q) (Real.cos P) else k (Real.sin Q) (Real.cos Q))) =
      k (Real.sin Q) (Real.cos Q) := by
    intro β k
    by_cases x : Real.cos P < -Real.sin P
    · rw [if_pos x]
      by_cases y : Real.cos Q = Real.cos P
      · rw [if_pos y, adj1 y]
      · rw [if_neg y]
    · rw [if_neg x]
      by_cases w : |Real.sin Q| = -Real.sin P
      · rw [if_pos w, adj2 w]
      · rw [if_neg w]
  obtain ⟨st, hst1, hst2, hst3, hst4⟩ : ∃ st, st = g.inverse_start (Real.sin P) (Real.cos P) 1 (Real.sin Q)
      (Real.cos Q) 1 lam (Real.sin lam) (Real.cos lam) #[0, 0, 0, 0, 0, 0, 0] ∧
      st.1.salp1 = Real.cos Q * Real.sin lam / h ∧
      st.1.calp1 = (Real.cos P * Real.sin Q - Real.sin P * Real.cos Q * Real.cos lam) / h ∧
      (st.2 = #[0, 0, 0, 0, 0, 0, 0] ∧ (st.1.sig12 = -1 ∨ (st.1.sig12 = Complex.arg ⟨Z, h⟩ ∧ st.1.dnm = 1))) := by
    obtain ⟨x1, x2, x3, x4⟩ := start_sphere g hf1 hn hep (Real.sin P) (Real.cos P) (Real.sin Q) (Real.cos Q) lam
      (Real.sin lam) (Real.cos lam) rfl rfl cQ0 sl0 ul
    rw [← eh] at x1 x2 x4
    rw [← eZ] at x4
    exact ⟨_, rfl, x1, x2, x3, x4⟩
  have lm := lambda_sphere g hf hf1 hep (Real.sin P) (Real.cos P) (Real.sin Q) (Real.cos Q) (Real.sin lam)
    (Real.cos lam) h sP cP0 cQ0 sl0 uP uQ ul absS h0 hsq
  simp only [] at lm
  rw [← eZ] at lm
  obtain ⟨lm1, lm2, lm3, lm4⟩ := lm
  have arg0 : 0 ≤ Complex.arg ⟨Z, h⟩ := Complex.arg_nonneg_iff.mpr h0.le
  have neg1 : ¬ (0 : ℝ) ≤ -1 := by norm_num
  have isNan (x : ℝ) : Num.isNan x = false := rfl
  have l3 : (0.0 : ℝ) = 0 := zero_lit
  have l4 : (-1.0 : ℝ) = -1 := by norm_num
  have mx' (x y : ℝ) : Num.max x y = max x y := rfl
  have msc : ¬ (p = -90 ∨ Real.sin lam = 0) := not_or.mpr ⟨pL, sne⟩
  unfold Geodesic.inverse_solution
  simp only [id_run, id_pure, id_bind, outmask_eq, no_scale, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ↓reduceIte, ad, lf1, lf2, ang_round_eq, isNeg, isNan, or_false, num_abs, num_lt, num_mul]
  by_cases c : |lat1| < |lat2|
  · have eL : lat2 = L := by rw [hL, if_pos c]
    have eS : lat1 = S := by rw [hS, if_pos c]
    have c' : (-1.0 : ℝ) < 0.0 := by norm_num
    simp only [c, c', ↓reduceIte]
    simp only [eL, eS, decide_eq_true_eq, l4, l1, l3, sign, ← ep, ← eq, ab, mul_zero, zero_mul, ite_self]
    simp only [sc, pP, pQ, hf1, mul_one, nP, nQ, mx', mP, mQ, num_neg, num_eq, num_copysign, num_abs, neg_neg,
      q90, pL, sne, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, no_area, has_dist, no_redl, sPne,
      and_false, false_and, not_true_eq_false, not_false_eq_true, ne_eq, hep, zero_mul, add_zero, num_sqrt,
      Real.sqrt_one, dg, ← el, show Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] from rfl]
    have fin : ∀ (p q u : Prop) [Decidable p] [Decidable q] [Decidable u], True := fun _ _ _ => trivial
    by_cases x : Real.cos P < -Real.sin P
    · by_cases y : Real.cos Q = Real.cos P
      · simp only [if_pos x, if_pos y, adj1 y, ← hst1]
        obtain ⟨hz0, hsig⟩ := hst4
        rcases hsig with s | ⟨s, dnm⟩
        · have tp : (0 : ℝ) < TOL0 := by
            show (0 : ℝ) < 2 ^ (-52 : ℤ)
            positivity
          have it : (0 : ℤ) < MAXIT1 (α := ℝ) := by show (0 : ℤ) < 20; decide
          simp only [s, num_ge, ge_iff_le, neg1, ↓reduceIte, hz0, hst2, hst3]
          rw [loop1 (σ := ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ)]
          case h =>
            intro i
            refine if_pos (Or.inl (Or.inr ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm1, abs_zero, one_mul]
            exact not_le.mpr tp
          simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm2, lm3, lm4, m3, lengths_arc, hb, zero_add]
          ring
        · simp only [s, num_ge, ge_iff_le, arg0, ↓reduceIte, dnm, mul_one, hb, apply_ite Inverse.s12, ite_self, zero_add]
          ring
      · simp only [if_pos x, if_neg y, ← hst1]
        obtain ⟨hz0, hsig⟩ := hst4
        rcases hsig with s | ⟨s, dnm⟩
        · have tp : (0 : ℝ) < TOL0 := by
            show (0 : ℝ) < 2 ^ (-52 : ℤ)
            positivity
          have it : (0 : ℤ) < MAXIT1 (α := ℝ) := by show (0 : ℤ) < 20; decide
          simp only [s, num_ge, ge_iff_le, neg1, ↓reduceIte, hz0, hst2, hst3]
          rw [loop1 (σ := ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ)]
          case h =>
            intro i
            refine if_pos (Or.inl (Or.inr ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm1, abs_zero, one_mul]
            exact not_le.mpr tp
          simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm2, lm3, lm4, m3, lengths_arc, hb, zero_add]
          ring
        · simp only [s, num_ge, ge_iff_le, arg0, ↓reduceIte, dnm, mul_one, hb, apply_ite Inverse.s12, ite_self, zero_add]
          ring
    · by_cases w : |Real.sin Q| = -Real.sin P
      · have e := adj2 w
        simp only [if_neg x, if_pos w]
        simp only [e] at hst1 hst3 lm1 lm2 lm3 lm4 ⊢
        simp only [← hst1]
        obtain ⟨hz0, hsig⟩ := hst4
        rcases hsig with s | ⟨s, dnm⟩
        · have tp : (0 : ℝ) < TOL0 := by
            show (0 : ℝ) < 2 ^ (-52 : ℤ)
            positivity
          have it : (0 : ℤ) < MAXIT1 (α := ℝ) := by show (0 : ℤ) < 20; decide
          simp only [s, num_ge, ge_iff_le, neg1, ↓reduceIte, hz0, hst2, hst3]
          rw [loop1 (σ := ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ)]
          case h =>
            intro i
            refine if_pos (Or.inl (Or.inr ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm1, abs_zero, one_mul]
            exact not_le.mpr tp
          simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm2, lm3, lm4, m3, lengths_arc, hb, zero_add]
          ring
        · simp only [s, num_ge, ge_iff_le, arg0, ↓reduceIte, dnm, mul_one, hb, apply_ite Inverse.s12, ite_self, zero_add]
          ring
      · simp only [if_neg x, if_neg w, ← hst1]
        obtain ⟨hz0, hsig⟩ := hst4
        rcases hsig with s | ⟨s, dnm⟩
        · have tp : (0 : ℝ) < TOL0 := by
            show (0 : ℝ) < 2 ^ (-52 : ℤ)
            positivity
          have it : (0 : ℤ) < MAXIT1 (α := ℝ) := by show (0 : ℤ) < 20; decide
          simp only [s, num_ge, ge_iff_le, neg1, ↓reduceIte, hz0, hst2, hst3]
          rw [loop1 (σ := ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ)]
          case h =>
            intro i
            refine if_pos (Or.inl (Or.inr ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm1, abs_zero, one_mul]
            exact not_le.mpr tp
          simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm2, lm3, lm4, m3, lengths_arc, hb, zero_add]
          ring
        · simp only [s, num_ge, ge_iff_le, arg0, ↓reduceIte, dnm, mul_one, hb, apply_ite Inverse.s12, ite_self, zero_add]
          ring
  · have eL : lat1 = L := by rw [hL, if_neg c]
    have eS : lat2 = S := by rw [hS, if_neg c]
    have c' : ¬ (1.0 : ℝ) < 0.0 := by norm_num
    simp only [c, c', ↓reduceIte]
    simp only [eL, eS, decide_eq_true_eq, l4, l1, l3, sign, ← ep, ← eq, ab, mul_zero, zero_mul, ite_self]
    simp only [sc, pP, pQ, hf1, mul_one, nP, nQ, mx', mP, mQ, num_neg, num_eq, num_copysign, num_abs, neg_neg,
      q90, pL, sne, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, no_area, has_dist, no_redl, sPne,
      and_false, false_and, not_true_eq_false, not_false_eq_true, ne_eq, hep, zero_mul, add_zero, num_sqrt,
      Real.sqrt_one, dg, ← el, show Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] from rfl]
    have fin : ∀ (p q u : Prop) [Decidable p] [Decidable q] [Decidable u], True := fun _ _ _ => trivial
    by_cases x : Real.cos P < -Real.sin P
    · by_cases y : Real.cos Q = Real.cos P
      · simp only [if_pos x, if_pos y, adj1 y, ← hst1]
        obtain ⟨hz0, hsig⟩ := hst4
        rcases hsig with s | ⟨s, dnm⟩
        · have tp : (0 : ℝ) < TOL0 := by
            show (0 : ℝ) < 2 ^ (-52 : ℤ)
            positivity
          have it : (0 : ℤ) < MAXIT1 (α := ℝ) := by show (0 : ℤ) < 20; decide
          simp only [s, num_ge, ge_iff_le, neg1, ↓reduceIte, hz0, hst2, hst3]
          rw [loop1 (σ := ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ)]
          case h =>
            intro i
            refine if_pos (Or.inl (Or.inr ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm1, abs_zero, one_mul]
            exact not_le.mpr tp
          simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm2, lm3, lm4, m3, lengths_arc, hb, zero_add]
          ring
        · simp only [s, num_ge, ge_iff_le, arg0, ↓reduceIte, dnm, mul_one, hb, apply_ite Inverse.s12, ite_self, zero_add]
          ring
      · simp only [if_pos x, if_neg y, ← hst1]
        obtain ⟨hz0, hsig⟩ := hst4
        rcases hsig with s | ⟨s, dnm⟩
        · have tp : (0 : ℝ) < TOL0 := by
            show (0 : ℝ) < 2 ^ (-52 : ℤ)
            positivity
          have it : (0 : ℤ) < MAXIT1 (α := ℝ) := by show (0 : ℤ) < 20; decide
          simp only [s, num_ge, ge_iff_le, neg1, ↓reduceIte, hz0, hst2, hst3]
          rw [loop1 (σ := ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ)]
          case h =>
            intro i
            refine if_pos (Or.inl (Or.inr ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm1, abs_zero, one_mul]
            exact not_le.mpr tp
          simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm2, lm3, lm4, m3, lengths_arc, hb, zero_add]
          ring
        · simp only [s, num_ge, ge_iff_le, arg0, ↓reduceIte, dnm, mul_one, hb, apply_ite Inverse.s12, ite_self, zero_add]
          ring
    · by_cases w : |Real.sin Q| = -Real.sin P
      · have e := adj2 w
        simp only [if_neg x, if_pos w]
        simp only [e] at hst1 hst3 lm1 lm2 lm3 lm4 ⊢
        simp only [← hst1]
        obtain ⟨hz0, hsig⟩ := hst4
        rcases hsig with s | ⟨s, dnm⟩
        · have tp : (0 : ℝ) < TOL0 := by
            show (0 : ℝ) < 2 ^ (-52 : ℤ)
            positivity
          have it : (0 : ℤ) < MAXIT1 (α := ℝ) := by show (0 : ℤ) < 20; decide
          simp only [s, num_ge, ge_iff_le, neg1, ↓reduceIte, hz0, hst2, hst3]
          rw [loop1 (σ := ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ)]
          case h =>
            intro i
            refine if_pos (Or.inl (Or.inr ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm1, abs_zero, one_mul]
            exact not_le.mpr tp
          simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm2, lm3, lm4, m3, lengths_arc, hb, zero_add]
          ring
        · simp only [s, num_ge, ge_iff_le, arg0, ↓reduceIte, dnm, mul_one, hb, apply_ite Inverse.s12, ite_self, zero_add]
          ring
      · simp only [if_neg x, if_neg w, ← hst1]
        obtain ⟨hz0, hsig⟩ := hst4
        rcases hsig with s | ⟨s, dnm⟩
        · have tp : (0 : ℝ) < TOL0 := by
            show (0 : ℝ) < 2 ^ (-52 : ℤ)
            positivity
          have it : (0 : ℤ) < MAXIT1 (α := ℝ) := by show (0 : ℤ) < 20; decide
          simp only [s, num_ge, ge_iff_le, neg1, ↓reduceIte, hz0, hst2, hst3]
          rw [loop1 (σ := ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ)]
          case h =>
            intro i
            refine if_pos (Or.inl (Or.inr ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm1, abs_zero, one_mul]
            exact not_le.mpr tp
          simp only [Bool.false_eq_true, ↓reduceIte, if_pos it, lm2, lm3, lm4, m3, lengths_arc, hb, zero_add]
          ring
        · simp only [s, num_ge, ge_iff_le, arg0, ↓reduceIte, dnm, mul_one, hb, apply_ite Inverse.s12, ite_self, zero_add]
          ring

/-- `new a 0` meets the sphere hypotheses of `inverse_solution_sphere`: what `inverse` returns as distance. -/
theorem inverse_new_sphere (a lat1 lon1 lat2 lon2 d : ℝ) (h1 : OffPole lat1) (h2 : OffPole lat2)
    (hne : ¬ (lat1 = 0 ∧ lat2 = 0)) (hd : (ang_diff lon1 lon2).1 = d) (d0 : d ≠ 0) (d1 : |d| < 180) :
    ((Geodesic.new a 0).inverse lat1 lon1 lat2 lon2).1 =
      a * Real.arccos (Real.sin (lat1 * (Real.pi / 180)) * Real.sin (lat2 * (Real.pi / 180)) +
        Real.cos (lat1 * (Real.pi / 180)) * Real.cos (lat2 * (Real.pi / 180)) * Real.cos (d * (Real.pi / 180))) := by
  obtain ⟨-, hf, hf1, -, hep, hn, hb, -⟩ := geodesic_new_fields a 0
  have hg : Sphere (Geodesic.new a 0) a :=
    ⟨hf, by rw [hf1]; ring, by rw [hep]; ring, by rw [hb]; ring⟩
  exact inverse_solution_sphere (Geodesic.new a 0) a lat1 lon1 lat2 lon2 d hg (by rw [hn]; simp) h1 h2 hne hd d0 d1

/-- Exchanging the two points does not change the distance. -/
theorem inverse_new_sphere_symm (a lat1 lon1 lat2 lon2 : ℝ) (h1 : OffPole lat1) (h2 : OffPole lat2)
    (hne : ¬ (lat1 = 0 ∧ lat2 = 0)) (d0 : (ang_diff lon1 lon2).1 ≠ 0) (d1 : |(ang_diff lon1 lon2).1| < 180) :
    ((Geodesic.new a 0).inverse lat2 lon2 lat1 lon1).1 = ((Geodesic.new a 0).inverse lat1 lon1 lat2 lon2).1 := by
  obtain ⟨d, hd⟩ : ∃ d, (ang_diff lon1 lon2).1 = d := ⟨_, rfl⟩
  rw [hd] at d0 d1
  have back : (ang_diff lon2 lon1).1 = -d := by
    obtain ⟨-, ⟨k, hk⟩, -⟩ := ang_diff_spec lon1 lon2
    obtain ⟨b, ⟨j, hj⟩, -⟩ := ang_diff_spec lon2 lon1
    rw [hd] at hk
    have s : (ang_diff lon2 lon1).1 + d = -360 * ((j + k : ℤ) : ℝ) := by push_cast; linarith
    have lt : |(ang_diff lon2 lon1).1 + d| < 360 := lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    rw [s, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 360)] at lt
    have z : j + k = 0 := by
      have : |((j + k : ℤ) : ℝ)| < 1 := by nlinarith
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast this)
    rw [z] at s
    simp only [Int.cast_zero, mul_zero] at s
    linarith
  rw [inverse_new_sphere a lat1 lon1 lat2 lon2 d h1 h2 hne hd d0 d1,
    inverse_new_sphere a lat2 lon2 lat1 lon1 (-d) h2 h1 (fun c => hne ⟨c.2, c.1⟩) back (neg_ne_zero.mpr d0)
      (by rwa [abs_neg]), neg_mul, Real.cos_neg, mul_comm (Real.sin (lat2 * (Real.pi / 180))),
    mul_comm (Real.cos (lat2 * (Real.pi / 180)))]

end ProjModel.Gen.geodesic.JoinJ1
