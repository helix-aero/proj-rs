import ProjProofs.Projections.Z6GeodInverseF

/-! # `geodesic`: the inverse problem, then the direct one, between two places that are very near -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

set_option maxHeartbeats 4000000 in
/-- What `inverse_start` answers when it solves the line by itself. -/
theorem z6_start_short (g : Geodesic ℝ) (s1 c1 d1 s2 c2 d2 lam sl cl D ω : ℝ) (c : Array ℝ)
    (hD : D = √(1 + g.ep2 * ((s1 + s2) ^ 2 / ((s1 + s2) ^ 2 + (c1 + c2) ^ 2)))) (hω : ω = lam / (g.f1 * D)) :
    let r := (g.inverse_start s1 c1 d1 s2 c2 d2 lam sl cl c).1
    let N := c1 * s2 - s1 * c2 * cos ω
    let M := c1 * s2 * cos ω - s1 * c2
    0 ≤ r.sig12 → (0 ≤ c2 * c1 + s2 * s1 ∧ s2 * c1 - c2 * s1 < 1 / 2 ∧ c2 * lam < 1 / 2) ∧ √((c2 * sin ω) ^ 2 + N ^ 2) < g.etol2 ∧
      r.sig12 = Complex.arg ⟨s1 * s2 + c1 * c2 * cos ω, √((c2 * sin ω) ^ 2 + N ^ 2)⟩ ∧ r.dnm = D ∧ (0 < c2 * sin ω →
      r.salp1 = c2 * sin ω / √((c2 * sin ω) ^ 2 + N ^ 2) ∧ r.calp1 = N / √((c2 * sin ω) ^ 2 + N ^ 2) ∧
      r.salp2 = c1 * sin ω / √((c1 * sin ω) ^ 2 + M ^ 2) ∧ r.calp2 = M / √((c1 * sin ω) ^ 2 + M ^ 2)) := by
  intro r N M
  have uo := sin_sq_add_cos_sq ω
  have calp : (if 0 ≤ cos ω then s2 * c1 - c2 * s1 + c2 * s1 * (sin ω * sin ω) / (1 + cos ω)
      else s2 * c1 + c2 * s1 - c2 * s1 * (sin ω * sin ω) / (1 - cos ω)) = N := by
    split_ifs with q
    · have d : 1 + cos ω ≠ 0 := (by linarith : 0 < 1 + cos ω).ne'
      rw [show sin ω * sin ω = (1 - cos ω) * (1 + cos ω) by linear_combination uo,
        show c2 * s1 * ((1 - cos ω) * (1 + cos ω)) / (1 + cos ω) = c2 * s1 * (1 - cos ω) by field_simp]
      simp only [N]; ring
    · have d : 1 - cos ω ≠ 0 := (by linarith [not_le.mp q] : 0 < 1 - cos ω).ne'
      rw [show sin ω * sin ω = (1 + cos ω) * (1 - cos ω) by linear_combination uo,
        show c2 * s1 * ((1 + cos ω) * (1 - cos ω)) / (1 - cos ω) = c2 * s1 * (1 + cos ω) by field_simp]
      simp only [N]; ring
  have calp' : s2 * c1 - c2 * s1 - c1 * s2 * (if 0 ≤ cos ω then sin ω * sin ω / (1 + cos ω) else 1 - cos ω) = M := by
    split_ifs with q
    · have d : 1 + cos ω ≠ 0 := (by linarith : 0 < 1 + cos ω).ne'
      rw [show sin ω * sin ω = (1 - cos ω) * (1 + cos ω) by linear_combination uo, mul_div_cancel_right₀ _ d]
      simp only [M]; ring
    · simp only [M]; ring
  have sq' (x : ℝ) : Gen.geodesic.sq x = x * x := by simp [Gen.geodesic.sq]
  have hD' : √(1 + g.ep2 * ((s1 + s2) * (s1 + s2) / ((s1 + s2) * (s1 + s2) + (c1 + c2) * (c1 + c2)))) = D := by rw [hD]; simp only [pow_two]
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  have l2 : (-1.0 : ℝ) = -1 := by norm_num
  have bsh : ∀ (p q u : Prop) [Decidable p] [Decidable q] [Decidable u],
      ((decide p && decide q && decide u) = true) = ((p ∧ q) ∧ u) := by simp
  obtain ⟨H, hH⟩ : ∃ H, H = √((c2 * sin ω) ^ 2 + N ^ 2) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Start ℝ × Array ℝ → Prop, P = fun r => 0 ≤ r.1.sig12 →
      (0 ≤ c2 * c1 + s2 * s1 ∧ s2 * c1 - c2 * s1 < 1 / 2 ∧ c2 * lam < 1 / 2) ∧ H < g.etol2 ∧
      r.1.sig12 = Complex.arg ⟨s1 * s2 + c1 * c2 * cos ω, H⟩ ∧ r.1.dnm = D ∧ (0 < c2 * sin ω → r.1.salp1 = c2 * sin ω / H ∧ r.1.calp1 = N / H ∧
      r.1.salp2 = c1 * sin ω / √((c1 * sin ω) ^ 2 + M ^ 2) ∧ r.1.calp2 = M / √((c1 * sin ω) ^ 2 + M ^ 2)) := ⟨_, rfl⟩
  have no (x y sa ca dnm : ℝ) (b : Array ℝ) :
      P (if ¬ x ≤ 0 then ({ sig12 := -1, salp1 := (norm2 x y).1, calp1 := (norm2 x y).2, salp2 := sa, calp2 := ca, dnm := dnm }, b)
        else ({ sig12 := -1, salp1 := 1, calp1 := 0, salp2 := sa, calp2 := ca, dnm := dnm }, b)) := by
    rw [hP]
    split_ifs <;> exact fun q => absurd q (by norm_num)
  have cut (q : Prop) [Decidable q] (x y : Start ℝ × Array ℝ) (h1 : P x) (h2 : P y) : P (if q then x else y) := by
    split_ifs <;> assumption
  have goal : P (g.inverse_start s1 c1 d1 s2 c2 d2 lam sl cl c) := by
    unfold Geodesic.inverse_start
    simp only [id_run, id_pure, id_bind, num_le, num_ge, num_lt, ge_iff_le, zero_lit, one_lit, l2, half, sq', num_mul, num_sub, num_add, num_div,
        num_sqrt,
      num_sin, num_cos, hD', ← hω, num_hypot, bsh, num_atan2]
    by_cases sh : (0 ≤ c2 * c1 + s2 * s1 ∧ s2 * c1 - c2 * s1 < 1 / 2) ∧ c2 * lam < 1 / 2
    · simp only [sh, calp, calp', ← hH, and_self, true_and, ↓reduceIte]
      by_cases sm : H < g.etol2
      · simp only [sm, ↓reduceIte]
        rw [hP]
        split_ifs with no
        · intro _
          exact ⟨⟨sh.1.1, sh.1.2, sh.2⟩, sm, rfl, rfl, fun east => absurd east (not_lt.mpr no)⟩
        · intro _
          refine ⟨⟨sh.1.1, sh.1.2, sh.2⟩, sm, rfl, rfl, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩ <;>
            simp only [norm2, id_run, id_pure, num_hypot, num_div, ← hH]
      · simp only [sm, ↓reduceIte]
        clear hP
        repeat' first
          | exact no _ _ _ _ _ _
          | apply cut
    · simp only [if_neg sh, sh, false_and, ↓reduceIte]
      clear hP
      repeat' first
        | exact no _ _ _ _ _ _
        | apply cut
  rw [hP] at goal
  rw [← hH]
  exact goal

attribute [local irreducible] Geodesic.lambda12 Geodesic.lengths Geodesic.inverse_start in
set_option maxHeartbeats 8000000 in
theorem z6_solution_arc (g : Geodesic ℝ) (lat1 lon1 lat2 lon2 d s1 c1 s2 c2 x1 y1 x2 y2 : ℝ) (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90)
    (hd : (ang_diff lon1 lon2).1 = d) (hs : sin (|d| * (π / 180)) ≠ 0) (hp : far lat1 lat2 * south lat1 lat2 ≠ -90)
    (e1 : sincosdx (far lat1 lat2 * south lat1 lat2) = (x1, y1)) (e2 : sincosdx (near lat1 lat2 * south lat1 lat2) = (x2, y2))
    (n1 : norm2 (x1 * g.f1) y1 = (s1, c1)) (n2 : norm2 (x2 * g.f1) y2 = (s2, c2)) (m1 : max (tiny : ℝ) c1 = c1) (m2 : max (tiny : ℝ) c2 = c2)
    (off : ¬ (s1 = 0 ∧ (g.f ≤ 0 ∨ g.f * 180 ≤ 180 - |d|))) (a1 : c2 = c1 → (if s2 < 0 then -|s1| else |s1|) = s2) (a2 : |s2| = -s1 → c1 = c2)
    (short : (g.inverse_start s1 c1 √(1 + g.ep2 * (s1 * s1)) s2 c2 √(1 + g.ep2 * (s2 * s2)) (|d| * (π / 180)) (sin (|d| * (π / 180)))
      (cos (|d| * (π / 180))) #[0, 0, 0, 0, 0, 0, 0]).1.sig12 ≥ 0) :
    let st := g.inverse_start s1 c1 √(1 + g.ep2 * (s1 * s1)) s2 c2 √(1 + g.ep2 * (s2 * s2)) (|d| * (π / 180)) (sin (|d| * (π / 180)))
      (cos (|d| * (π / 180))) #[0, 0, 0, 0, 0, 0, 0]
    let sol := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
    let W : ℝ := if d < 0 then -1 else 1
    sol.s12 = st.1.sig12 * g.b * st.1.dnm ∧
      (|lat1| < |lat2| → sol.salp1 = st.1.salp2 * W ∧ sol.calp1 = -(st.1.calp2 * south lat1 lat2) ∧ sol.salp2 = st.1.salp1 * W ∧
        sol.calp2 = -(st.1.calp1 * south lat1 lat2)) ∧
      (¬ |lat1| < |lat2| → sol.salp1 = st.1.salp1 * W ∧ sol.calp1 = st.1.calp1 * south lat1 lat2 ∧ sol.salp2 = st.1.salp2 * W ∧
        sol.calp2 = st.1.calp2 * south lat1 lat2) := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := z6_masks
  have ad : ang_diff lon1 lon2 = (d, 0) := Prod.ext hd (ang_diff_spec lon1 lon2).2.2
  have isNeg (x : ℝ) : Num.isSignNegative x = decide (x < 0) := rfl
  have isNan (x : ℝ) : Num.isNan x = false := rfl
  have lf1 := x3_d_lat_fix lat1 h1
  have lf2 := x3_d_lat_fix lat2 h2
  have q90 : (QD : ℝ) = 90 := by simp [QD]; norm_num
  have dg : (DEGREE : ℝ) = Real.pi / 180 := by simp [DEGREE, HD]; norm_num
  have sc : sincosde |d| 0 = (sin (|d| * (π / 180)), cos (|d| * (π / 180))) := by rw [sincosde_eq, add_zero]
  have l4 : (-1.0 : ℝ) = -1 := by norm_num
  have ab : d * (if d < 0 then -1 else 1) = |d| := by
    split_ifs with w
    · rw [abs_of_neg w]; ring
    · rw [abs_of_nonneg (not_lt.mp w)]; ring
  have z7 : Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := rfl
  have sq' (x : ℝ) : Gen.geodesic.sq x = x * x := by simp [Gen.geodesic.sq]
  have mx' (x y : ℝ) : Num.max x y = max x y := rfl
  have c5 : ¬ (1 : ℝ) < 0 := by norm_num
  have c6 : (-1 : ℝ) < 0 := by norm_num
  have h180 : (HD : ℝ) = 180 := by simp [HD]; norm_num
  have off' := eq_false off
  intro st sol W
  have hst : st = g.inverse_start s1 c1 √(1 + g.ep2 * (s1 * s1)) s2 c2 √(1 + g.ep2 * (s2 * s2)) (|d| * (π / 180)) (sin (|d| * (π / 180)))
      (cos (|d| * (π / 180))) #[0, 0, 0, 0, 0, 0, 0] := rfl
  have hsol : sol = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := rfl
  rw [← hst] at short
  clear_value st sol
  simp only [W]
  clear W
  have undo (x w : ℝ) : x * (-1 * (w * -1)) = x * w ∧ x * (-1 * w) = -(x * w) := ⟨by ring, by ring⟩
  by_cases c : |lat1| < |lat2|
  · have fr : far lat1 lat2 = lat2 := if_pos c
    have nr : near lat1 lat2 = lat1 := if_pos c
    have so : (if lat2 < 0 then (1 : ℝ) else -1) = south lat1 lat2 := by unfold south; rw [fr]
    rw [fr] at hp e1
    rw [nr] at e2
    unfold Geodesic.inverse_solution at hsol
    simp only [id_run, id_pure, id_bind, w1, w2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ad, lf1, lf2, ang_round_eq,
      isNeg, isNan, or_false, num_abs, num_lt, num_mul, c, zero_lit, one_lit, l4, c5, c6, decide_eq_true_eq, so, mul_zero, zero_mul, ab, sc, e1, e2,
          n1, n2,
      mx', m1, m2, num_eq, num_copysign, num_neg, q90, hp, hs, Bool.or_false, w3, w4, w5, w6, off', h180, num_sub, sub_zero, num_ge, num_le,
          ge_iff_le, true_and, and_false, false_and, not_false_eq_true,
      num_add, num_sqrt, sq', dg, z7] at hsol
    have pick : sol.s12 = st.1.sig12 * g.b * st.1.dnm ∧ sol.salp1 = st.1.salp2 * (if d < 0 then -1 else 1) ∧
        sol.calp1 = -(st.1.calp2 * south lat1 lat2) ∧ sol.salp2 = st.1.salp1 * (if d < 0 then -1 else 1) ∧ sol.calp2 =
            -(st.1.calp1 * south lat1 lat2) := by
      by_cases x : c1 < -s1
      · by_cases y : c2 = c1
        · simp only [if_pos x, if_pos y, a1 y, ← hst, if_pos short] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
        · simp only [if_pos x, if_neg y, ← hst, if_pos short] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
      · by_cases y : |s2| = -s1
        · have e := a2 y
          simp only [if_neg x, if_pos y] at hsol
          simp only [e] at hst hsol
          simp only [← hst, if_pos short] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self, e]
        · simp only [if_neg x, if_neg y, ← hst, if_pos short] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
    exact ⟨pick.1, fun _ => pick.2, fun h => absurd c h⟩
  · have fr : far lat1 lat2 = lat1 := if_neg c
    have nr : near lat1 lat2 = lat2 := if_neg c
    have so : (if lat1 < 0 then (1 : ℝ) else -1) = south lat1 lat2 := by unfold south; rw [fr]
    rw [fr] at hp e1
    rw [nr] at e2
    unfold Geodesic.inverse_solution at hsol
    simp only [id_run, id_pure, id_bind, w1, w2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ad, lf1, lf2, ang_round_eq,
      isNeg, isNan, or_false, num_abs, num_lt, num_mul, c, zero_lit, one_lit, l4, c5, c6, decide_eq_true_eq, so, mul_zero, zero_mul, ab, sc, e1, e2,
          n1, n2,
      mx', m1, m2, num_eq, num_copysign, num_neg, q90, hp, hs, Bool.or_false, w3, w4, w5, w6, off', h180, num_sub, sub_zero, num_ge, num_le,
          ge_iff_le, true_and, and_false, false_and, not_false_eq_true,
      num_add, num_sqrt, sq', dg, z7] at hsol
    have pick : sol.s12 = st.1.sig12 * g.b * st.1.dnm ∧ sol.salp1 = st.1.salp1 * (if d < 0 then -1 else 1) ∧
        sol.calp1 = st.1.calp1 * south lat1 lat2 ∧ sol.salp2 = st.1.salp2 * (if d < 0 then -1 else 1) ∧ sol.calp2 = st.1.calp2 * south lat1 lat2 := by
      by_cases x : c1 < -s1
      · by_cases y : c2 = c1
        · simp only [if_pos x, if_pos y, a1 y, ← hst, if_pos short] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
        · simp only [if_pos x, if_neg y, ← hst, if_pos short] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
      · by_cases y : |s2| = -s1
        · have e := a2 y
          simp only [if_neg x, if_pos y] at hsol
          simp only [e] at hst hsol
          simp only [← hst, if_pos short] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self, e]
        · simp only [if_neg x, if_neg y, ← hst, if_pos short] at hsol
          rw [hsol]
          simp only [zero_add, one_mul, undo, true_and, and_self]
    exact ⟨pick.1, fun h => absurd h c, fun _ => pick.2⟩

end ProjModel.Z6Geod
