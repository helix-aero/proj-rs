import ProjProofs.Core.GeodFullMeridian
import ProjProofs.Projections.Z6GeodInverseC

/-! # `geodesic`: `inverse_solution`, then `direct` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_masks : Rs.bitAnd (GEOD_DISTANCE (α := ℝ)) (OUT_ALL (α := ℝ)) = 1024 ∧ Rs.bitAnd 1024 (GEOD_GEODESICSCALE (α := ℝ)) = 0 ∧
    Rs.bitAnd 1024 (GEOD_AREA (α := ℝ)) = 0 ∧ Rs.bitAnd 1024 (GEOD_REDUCEDLENGTH (α := ℝ)) = 0 ∧ Rs.bitAnd 1024 (GEOD_DISTANCE (α := ℝ)) ≠ 0 ∧
    Rs.bitOr (WANT_S12B (α := ℝ)) (WANT_M12B (α := ℝ)) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Rs.bitAnd (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) 32640 = 1024; decide
  · show Rs.bitAnd 1024 (Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2)) = 0; decide
  · show Rs.bitAnd 1024 (Rs.bitOr (Rs.shl 1 14) (Rs.shl 1 4)) = 0; decide
  · show Rs.bitAnd 1024 (Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2)) = 0; decide
  · show Rs.bitAnd 1024 (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) ≠ 0; decide
  · show Rs.bitOr 1 2 = 3; decide

/-- The place farther from the equator, or the first one. -/
noncomputable def far (lat1 lat2 : ℝ) : ℝ := if |lat1| < |lat2| then lat2 else lat1
/-- The other place. -/
noncomputable def near (lat1 lat2 : ℝ) : ℝ := if |lat1| < |lat2| then lat1 else lat2
/-- The sign that puts the farther place south of the equator. -/
noncomputable def south (lat1 lat2 : ℝ) : ℝ := if far lat1 lat2 < 0 then 1 else -1

attribute [local irreducible] Geodesic.lambda12 Geodesic.lengths Geodesic.inverse_start in
set_option maxHeartbeats 8000000 in
theorem z6_solution_rounds (g : Geodesic ℝ) (lat1 lon1 lat2 lon2 d s1 c1 s2 c2 x1 y1 x2 y2 : ℝ) (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90)
    (hd : (ang_diff lon1 lon2).1 = d) (hs : sin (|d| * (π / 180)) ≠ 0) (hp : far lat1 lat2 * south lat1 lat2 ≠ -90)
    (e1 : sincosdx (far lat1 lat2 * south lat1 lat2) = (x1, y1)) (e2 : sincosdx (near lat1 lat2 * south lat1 lat2) = (x2, y2))
    (n1 : norm2 (x1 * g.f1) y1 = (s1, c1)) (n2 : norm2 (x2 * g.f1) y2 = (s2, c2)) (m1 : max (tiny : ℝ) c1 = c1) (m2 : max (tiny : ℝ) c2 = c2)
    (off : ¬ (s1 = 0 ∧ (g.f ≤ 0 ∨ g.f * 180 ≤ 180 - |d|))) (a1 : c2 = c1 → (if s2 < 0 then -|s1| else |s1|) = s2) (a2 : |s2| = -s1 → c1 = c2)
    (long : ¬ (g.inverse_start s1 c1 √(1 + g.ep2 * (s1 * s1)) s2 c2 √(1 + g.ep2 * (s2 * s2)) (|d| * (π / 180)) (sin (|d| * (π / 180)))
      (cos (|d| * (π / 180))) #[0, 0, 0, 0, 0, 0, 0]).1.sig12 ≥ 0) :
    let st := g.inverse_start s1 c1 √(1 + g.ep2 * (s1 * s1)) s2 c2 √(1 + g.ep2 * (s2 * s2)) (|d| * (π / 180)) (sin (|d| * (π / 180)))
      (cos (|d| * (π / 180))) #[0, 0, 0, 0, 0, 0, 0]
    let R := rounds g s1 c1 √(1 + g.ep2 * (s1 * s1)) s2 c2 √(1 + g.ep2 * (s2 * s2)) (sin (|d| * (π / 180)))
        (cos (|d| * (π / 180))) st.1.salp1 st.1.calp1 st.2
    let sol := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
    let W : ℝ := if d < 0 then -1 else 1
    sol.s12 = (g.lengths R.lam.eps R.lam.sig12 R.lam.p1 R.lam.p2 (c1, c2) 3 R.ca).1.s12b * g.b ∧
      (|lat1| < |lat2| → sol.salp1 = R.lam.salp2 * W ∧ sol.calp1 = -(R.lam.calp2 * south lat1 lat2) ∧ sol.salp2 = R.salp1 * W ∧
        sol.calp2 = -(R.calp1 * south lat1 lat2)) ∧
      (¬ |lat1| < |lat2| → sol.salp1 = R.salp1 * W ∧ sol.calp1 = R.calp1 * south lat1 lat2 ∧ sol.salp2 = R.lam.salp2 * W ∧
        sol.calp2 = R.lam.calp2 * south lat1 lat2) := by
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
  intro st R sol W
  have hst : st = g.inverse_start s1 c1 √(1 + g.ep2 * (s1 * s1)) s2 c2 √(1 + g.ep2 * (s2 * s2)) (|d| * (π / 180)) (sin (|d| * (π / 180)))
      (cos (|d| * (π / 180))) #[0, 0, 0, 0, 0, 0, 0] := rfl
  have hR : R = rounds g s1 c1 √(1 + g.ep2 * (s1 * s1)) s2 c2 √(1 + g.ep2 * (s2 * s2)) (sin (|d| * (π / 180))) (cos (|d| * (π / 180)))
      st.1.salp1 st.1.calp1 st.2 := rfl
  have hsol : sol = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := rfl
  rw [← hst] at long
  clear_value st R sol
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
    unfold rounds at hR
    simp only [id_run, id_pure, id_bind, w1, w2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ad, lf1, lf2, ang_round_eq,
      isNeg, isNan, or_false, num_abs, num_lt, num_mul, c, zero_lit, one_lit, l4, c5, c6, decide_eq_true_eq, so, mul_zero, zero_mul, ab, sc, e1, e2,
          n1, n2,
      mx', m1, m2, num_eq, num_copysign, num_neg, q90, hp, hs, Bool.or_false, w3, w4, w5, w6, off', h180, num_sub, sub_zero, num_ge, num_le,
          ge_iff_le, true_and, and_false, false_and, not_false_eq_true,
      num_add, num_sqrt, sq', dg, z7] at hsol
    simp only [id_run, id_pure, id_bind, Bool.false_eq_true, ↓reduceIte, or_false, num_abs, num_lt, num_mul, zero_lit, one_lit, l4, c5, c6,
        decide_eq_true_eq,
      mul_zero, zero_mul, num_eq, num_neg, and_false, false_and, not_false_eq_true, num_add, num_sqrt] at hR
    have pick : sol.s12 = (g.lengths R.lam.eps R.lam.sig12 R.lam.p1 R.lam.p2 (c1, c2) 3 R.ca).1.s12b * g.b ∧ sol.salp1 = R.lam.salp2 *
        (if d < 0 then -1 else 1) ∧
        sol.calp1 = -(R.lam.calp2 * south lat1 lat2) ∧ sol.salp2 = R.salp1 * (if d < 0 then -1 else 1) ∧ sol.calp2 = -(R.calp1 * south lat1 lat2) :=
            by
      by_cases x : c1 < -s1
      · by_cases y : c2 = c1
        · simp only [if_pos x, if_pos y, a1 y, ← hst, if_neg long] at hsol
          rw [hsol, hR]
          simp only [zero_add, one_mul, undo, true_and, and_self]
        · simp only [if_pos x, if_neg y, ← hst, if_neg long] at hsol
          rw [hsol, hR]
          simp only [zero_add, one_mul, undo, true_and, and_self]
      · by_cases y : |s2| = -s1
        · have e := a2 y
          simp only [if_neg x, if_pos y] at hsol
          simp only [e] at hst hsol hR
          simp only [← hst, if_neg long] at hsol
          rw [hsol, hR]
          simp only [zero_add, one_mul, undo, true_and, and_self, e]
        · simp only [if_neg x, if_neg y, ← hst, if_neg long] at hsol
          rw [hsol, hR]
          simp only [zero_add, one_mul, undo, true_and, and_self]
    exact ⟨pick.1, fun _ => pick.2, fun h => absurd c h⟩
  · have fr : far lat1 lat2 = lat1 := if_neg c
    have nr : near lat1 lat2 = lat2 := if_neg c
    have so : (if lat1 < 0 then (1 : ℝ) else -1) = south lat1 lat2 := by unfold south; rw [fr]
    rw [fr] at hp e1
    rw [nr] at e2
    unfold Geodesic.inverse_solution at hsol
    unfold rounds at hR
    simp only [id_run, id_pure, id_bind, w1, w2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ad, lf1, lf2, ang_round_eq,
      isNeg, isNan, or_false, num_abs, num_lt, num_mul, c, zero_lit, one_lit, l4, c5, c6, decide_eq_true_eq, so, mul_zero, zero_mul, ab, sc, e1, e2,
          n1, n2,
      mx', m1, m2, num_eq, num_copysign, num_neg, q90, hp, hs, Bool.or_false, w3, w4, w5, w6, off', h180, num_sub, sub_zero, num_ge, num_le,
          ge_iff_le, true_and, and_false, false_and, not_false_eq_true,
      num_add, num_sqrt, sq', dg, z7] at hsol
    simp only [id_run, id_pure, id_bind, Bool.false_eq_true, ↓reduceIte, or_false, num_abs, num_lt, num_mul, zero_lit, one_lit, l4, c5, c6,
        decide_eq_true_eq,
      mul_zero, zero_mul, num_eq, num_neg, and_false, false_and, not_false_eq_true, num_add, num_sqrt] at hR
    have pick : sol.s12 = (g.lengths R.lam.eps R.lam.sig12 R.lam.p1 R.lam.p2 (c1, c2) 3 R.ca).1.s12b * g.b ∧ sol.salp1 = R.salp1 *
        (if d < 0 then -1 else 1) ∧
        sol.calp1 = R.calp1 * south lat1 lat2 ∧ sol.salp2 = R.lam.salp2 * (if d < 0 then -1 else 1) ∧ sol.calp2 = R.lam.calp2 * south lat1 lat2 := by
      by_cases x : c1 < -s1
      · by_cases y : c2 = c1
        · simp only [if_pos x, if_pos y, a1 y, ← hst, if_neg long] at hsol
          rw [hsol, hR]
          simp only [zero_add, one_mul, undo, true_and, and_self]
        · simp only [if_pos x, if_neg y, ← hst, if_neg long] at hsol
          rw [hsol, hR]
          simp only [zero_add, one_mul, undo, true_and, and_self]
      · by_cases y : |s2| = -s1
        · have e := a2 y
          simp only [if_neg x, if_pos y] at hsol
          simp only [e] at hst hsol hR
          simp only [← hst, if_neg long] at hsol
          rw [hsol, hR]
          simp only [zero_add, one_mul, undo, true_and, and_self, e]
        · simp only [if_neg x, if_neg y, ← hst, if_neg long] at hsol
          rw [hsol, hR]
          simp only [zero_add, one_mul, undo, true_and, and_self]
    exact ⟨pick.1, fun h => absurd h c, fun _ => pick.2⟩

end ProjModel.Z6Geod
