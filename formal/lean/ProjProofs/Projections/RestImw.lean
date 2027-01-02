import ProjProofs.LemmasB
import ProjModel.Gen.projections.imw_p.s02

/-! # `imw_p`: the central meridian, and the points where the chosen meridian meets the standard parallels -/

namespace ProjModel.Gen.projections.imw_p

open Real LemmasB

/-- The central meridian is drawn straight: easting 0 at every latitude, whatever the constants. -/
theorem Imw.central_meridianE7 (self : Imw ℝ) (phi x y : ℝ)
    (ok : Imw.forward self 0 phi = .ok (x, y)) : x = 0 := by
  have h : (Imw.locate self 0 phi).1 = 0 := by
    unfold Imw.locate
    num_goal
    simp only [Id.run, pure, zero_mul, sin_zero, cos_zero, sub_self, mul_zero]
    split_ifs <;> simp
  unfold Imw.forward at ok
  num_at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  rw [← ok.1]; exact h

/-- The algebra of the intersection of the chord with a parallel: it gives the end of the chord back. -/
theorem chord_pointE7 (r S C s phi I X Y : ℝ) (hsc : S ^ 2 + C ^ 2 = 1) (hC : 0 ≤ C) (hslope : 0 ≤ C - s * S)
    (hn : 0 < phi → 0 < r) (hs : ¬0 < phi → r < 0) (hI : I = r * (S + s * C))
    (hX : X = (I + (if 0 < phi then -(s * √(r * r * (1 + s * s) - I * I))
      else s * √(r * r * (1 + s * s) - I * I))) / (1 + s * s))
    (hY : Y = if 0 < phi then -√(r * r - X * X) else √(r * r - X * X)) :
    X = r * S ∧ Y = -(r * C) := by
  have h1 : (1 + s * s) ≠ 0 := by nlinarith [mul_self_nonneg s]
  have e : r * r * (1 + s * s) - I * I = (r * (C - s * S)) ^ 2 := by
    rw [hI]; linear_combination -(r ^ 2 * (1 + s ^ 2)) * hsc
  have e' : r * r - (r * S) * (r * S) = (r * C) ^ 2 := by linear_combination -r ^ 2 * hsc
  have hx : X = r * S := by
    rw [hX, e, sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hslope, hI, div_eq_iff h1]
    split_ifs with hp
    · rw [abs_of_pos (hn hp)]; ring
    · rw [abs_of_neg (hs hp)]; ring
  refine ⟨hx, ?_⟩
  rw [hY, hx, e', sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hC]
  split_ifs with hp
  · rw [abs_of_pos (hn hp)]
  · rw [abs_of_neg (hs hp)]; ring

/-- The radius of a parallel has the sign of its latitude. -/
theorem radius_signE7 (es phi : ℝ) (es1 : es < 1) (es0 : 0 ≤ es) (h0 : phi ≠ 0) (hp : |phi| < π / 2) :
    (0 < phi → 0 < 1 / (tan phi * √(1 - es * sin phi * sin phi))) ∧
      (¬0 < phi → 1 / (tan phi * √(1 - es * sin phi * sin phi)) < 0) := by
  have hq : 0 < √(1 - es * sin phi * sin phi) := by
    refine sqrt_pos.mpr ?_
    nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  obtain ⟨l, u⟩ := abs_lt.mp hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact one_div_pos.mpr (mul_pos (tan_pos_of_pos_of_lt_pi_div_two h u) hq)
  · have hneg : phi < 0 := lt_of_le_of_ne (not_lt.mp h) h0
    have : tan phi < 0 := by
      have := tan_pos_of_pos_of_lt_pi_div_two (neg_pos.mpr hneg) (by linarith : -phi < π / 2)
      rw [tan_neg] at this; linarith
    exact one_div_neg.mpr (mul_neg_of_neg_of_pos this hq)

/-- The two points of the meridian `lam1` on the standard parallels, as `build` places them: `(x1, y1)` by
`standard_parallel`, `(x2, y2)` on the second circle, and the two straight lines through them in the meridian distance. -/
structure Imw.PointsE7 (o : Imw ℝ) (lam1 x1 y1 x2 y2 : ℝ) : Prop where
  mode : o.mode = .NeitherZero
  r1 : o.r1 = 1 / (tan o.phi1 * √(1 - o.es * sin o.phi1 * sin o.phi1))
  r2 : o.r2 = 1 / (tan o.phi2 * √(1 - o.es * sin o.phi2 * sin o.phi2))
  sin1 : o.sin1 = sin o.phi1
  sin2 : o.sin2 = sin o.phi2
  ex1 : x1 = o.r1 * sin (lam1 * o.sin1)
  ey1 : y1 = o.r1 * (1 - cos (lam1 * o.sin1))
  ex2 : x2 = o.r2 * sin (lam1 * o.sin2)
  ey2 : y2 = o.c2 + o.r2 * (1 - cos (lam1 * o.sin2))
  xm1 : o.pp + o.qp * Gen.projmath.Meridian.forward o.meridian o.phi1 = x1
  ym1 : o.p_coeff + o.q_coeff * Gen.projmath.Meridian.forward o.meridian o.phi1 = y1
  xm2 : o.pp + o.qp * Gen.projmath.Meridian.forward o.meridian o.phi2 = x2
  ym2 : o.p_coeff + o.q_coeff * Gen.projmath.Meridian.forward o.meridian o.phi2 = y2

set_option maxHeartbeats 1000000 in
/-- The meridian `lam1` crosses the first standard parallel exactly at `(x1, y1)`, when the chord to the second point is
not steeper than the parallel's tangent. -/
theorem Imw.forward_parallel1E7 (o : Imw ℝ) (lam1 x1 y1 x2 y2 : ℝ) (h : o.PointsE7 lam1 x1 y1 x2 y2)
    (es0 : 0 ≤ o.es) (es1 : o.es < 1) (flat : FLAT ≤ |o.phi1|) (hp : |o.phi1| < π / 2) (hy : y2 ≠ y1)
    (hC : 0 ≤ cos (lam1 * sin o.phi1))
    (hslope : 0 ≤ cos (lam1 * sin o.phi1) - (x2 - x1) / (y2 - y1) * sin (lam1 * sin o.phi1)) :
    Imw.forward o lam1 o.phi1 = .ok (x1, y1) := by
  obtain ⟨hm, hr1, _, hs1, _, hx1, hy1, hx2, hy2, hxm, hym, _, _⟩ := h
  have h0 : o.phi1 ≠ 0 := fun h => by
    rw [h, abs_zero] at flat
    exact absurd flat (not_le.mpr (show (0 : ℝ) < 1.0e-5 by norm_num))
  obtain ⟨hn, hs⟩ := radius_signE7 o.es o.phi1 es1 es0 h0 hp
  rw [← hr1] at hn hs
  rw [hs1] at hx1 hy1
  have hsc := sin_sq_add_cos_sq (lam1 * sin o.phi1)
  have key : Imw.locate o lam1 o.phi1 = (x1, y1, y1) := by
    unfold Imw.locate
    num_goal
    have e : o.r1 * o.r1 - x1 * x1 = (o.r1 * cos (lam1 * sin o.phi1)) ^ 2 := by
      rw [hx1]; linear_combination -o.r1 ^ 2 * hsc
    have hI : x1 + (x2 - x1) / (y2 - y1) * (o.r1 - y1) =
        o.r1 * (sin (lam1 * sin o.phi1) + (x2 - x1) / (y2 - y1) * cos (lam1 * sin o.phi1)) := by
      have : o.r1 - y1 = o.r1 * cos (lam1 * sin o.phi1) := by rw [hy1]; ring
      rw [this]; nth_rewrite 1 [hx1]; ring
    obtain ⟨a, b⟩ := chord_pointE7 o.r1 _ _ ((x2 - x1) / (y2 - y1)) o.phi1 _ _ _ hsc hC hslope hn hs hI rfl rfl
    have hr : o.r1 - o.r1 * cos (lam1 * sin o.phi1) = y1 := by rw [hy1]; ring
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have np : ¬0 < o.phi1 := not_lt.mpr hlt.le
      have hc : -√(o.r1 * o.r1 - x1 * x1) + (y1 - o.r1) = 0 := by
        rw [e, sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hC, abs_of_neg (hs np), hy1]; ring
      simp only [if_neg np] at a b
      simp only [not_lt.mpr flat, hlt, np, ite_false, ite_true, Id.run, pure, hxm, hym, hm, reduceCtorEq, hs1, ← hr1, ← hx2,
        ← hy2, ← hx1, ← hy1, hc, zero_add]
      simp only [a] at b ⊢
      simp only [b, ← sub_eq_neg_add, hr]
      exact congrArg (fun t => (t, y1, y1)) hx1.symm
    · have np : ¬o.phi1 < 0 := not_lt.mpr hgt.le
      have hc : √(o.r1 * o.r1 - x1 * x1) + (y1 - o.r1) = 0 := by
        rw [e, sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hC, abs_of_pos (hn hgt), hy1]; ring
      simp only [if_pos hgt] at a b
      simp only [not_lt.mpr flat, hgt, np, ite_false, ite_true, Id.run, pure, hxm, hym, hm, reduceCtorEq, hs1, ← hr1, ← hx2,
        ← hy2, ← hx1, ← hy1, hc, zero_add]
      simp only [a] at b ⊢
      simp only [b, ← sub_eq_neg_add, hr]
      exact congrArg (fun t => (t, y1, y1)) hx1.symm
  unfold Imw.forward
  rw [key]

set_option maxHeartbeats 2000000 in
/-- What `build` accepts: the parallels stored are `lat_1` and `lat_2` sorted; when both are off the equator and their
meridian distances differ, the constants are those of `Imw.PointsE7` (the hypothesis of `Imw.forward_parallel1E7`), and
when the eastings are no further apart than the meridian arc, the two points are exactly that arc apart. -/
theorem build_pointsE7 (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (ok : build "imw_p" params frame = .ok (some step)) :
    ∃ o : Imw ℝ, ∃ a b : Option ℝ, step = Gen.engine.classic_step frame (Imw.toKernel o) ∧
      Gen.engine.Params.radians params "lat_1" = .ok a ∧ Gen.engine.Params.radians params "lat_2" = .ok b ∧
      o.phi1 = min (a.getD 0) (b.getD 0) ∧ o.phi2 = max (a.getD 0) (b.getD 0) ∧ o.es = frame.earth.es ∧
      o.meridian = Gen.projmath.Meridian.new frame.earth.n' ∧
      (o.phi1 ≠ 0 → o.phi2 ≠ 0 →
        Gen.projmath.Meridian.forward o.meridian o.phi2 ≠ Gen.projmath.Meridian.forward o.meridian o.phi1 →
        ∃ lam1 x1 y1 x2 y2, o.PointsE7 lam1 x1 y1 x2 y2 ∧
          ((x2 - x1) ^ 2 ≤
              (Gen.projmath.Meridian.forward o.meridian o.phi2 - Gen.projmath.Meridian.forward o.meridian o.phi1) ^ 2 →
            (x2 - x1) ^ 2 + (y2 - y1) ^ 2 =
              (Gen.projmath.Meridian.forward o.meridian o.phi2 -
                Gen.projmath.Meridian.forward o.meridian o.phi1) ^ 2)) := by
  have key : ∀ (lam1 p1 p2 es : ℝ) (M : Gen.projmath.Meridian ℝ) (r1 r2 x1 y1 x2 t2 : ℝ),
      r1 = 1 / (tan p1 * √(1 - es * sin p1 * sin p1)) → r2 = 1 / (tan p2 * √(1 - es * sin p2 * sin p2)) →
      x1 = r1 * sin (lam1 * sin p1) → y1 = r1 * (1 - cos (lam1 * sin p1)) →
      x2 = r2 * sin (lam1 * sin p2) → t2 = r2 * (1 - cos (lam1 * sin p2)) →
      ∀ m1 m2 y2 inv : ℝ, m1 = Gen.projmath.Meridian.forward M p1 → m2 = Gen.projmath.Meridian.forward M p2 →
      y2 = √((m2 - m1) * (m2 - m1) - (x2 - x1) * (x2 - x1)) + y1 → inv = 1 / (m2 - m1) → m2 ≠ m1 →
      (⟨(m2 * y1 - m1 * y2) * inv, (m2 * x1 - m1 * x2) * inv, (y2 - y1) * inv, (x2 - x1) * inv, r1, r2, sin p1,
          sin p2, y2 - t2, p1, p2, .NeitherZero, es, M⟩ : Imw ℝ).PointsE7 lam1 x1 y1 x2 y2 ∧
        ((x2 - x1) ^ 2 ≤ (m2 - m1) ^ 2 → (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = (m2 - m1) ^ 2) := by
    intro lam1 p1 p2 es M r1 r2 x1 y1 x2 t2 h1 h2 h3 h4 h5 h6 m1 m2 y2 inv hm1 hm2 hy hinv hne
    have hd : m2 - m1 ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨?_, fun hle => ?_⟩
    · refine ⟨rfl, h1, h2, rfl, rfl, h3, h4, h5, by rw [h6]; ring, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [← hm1, ← hm2, hinv]
        field_simp
        ring
    · rw [hy, add_sub_cancel_right, sq_sqrt (by nlinarith)]; ring
  have one : (1.0 : ℝ) = 1 := by norm_num
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  unfold build at ok
  simp only [ne_eq, not_true_eq_false, ite_false, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  cases ha : Gen.engine.Params.radians (α := ℝ) params "lat_1" with
  | error e => rw [ha] at ok; cases ok
  | ok a =>
    cases hb : Gen.engine.Params.radians (α := ℝ) params "lat_2" with
    | error e => rw [ha, hb] at ok; cases ok
    | ok b =>
      rw [ha, hb] at ok
      simp only at ok
      split at ok
      · cases ok
      simp only [zero] at ok
      by_cases hab : b.getD 0 < a.getD 0 <;> [rw [if_pos hab] at ok; rw [if_neg hab] at ok] <;>
        by_cases hl : Gen.engine.Params.flag (α := ℝ) params "lon_1" = true <;>
        [rw [if_pos hl] at ok; rw [if_neg hl] at ok; rw [if_pos hl] at ok; rw [if_neg hl] at ok] <;>
        (try (cases hv : Gen.engine.Params.radians (α := ℝ) params "lon_1" <;> rw [hv] at ok <;> try (cases ok; done))) <;>
        (simp only [Except.ok.injEq, Option.some.injEq] at ok
         subst ok
         refine ⟨_, a, b, rfl, rfl, rfl, ?_, ?_, rfl, rfl, fun h1 h2 hne => ?_⟩
         · first
             | exact (min_eq_right (le_of_lt hab)).symm
             | exact (min_eq_left (not_lt.mp hab)).symm
         · first
             | exact (max_eq_left (le_of_lt hab)).symm
             | exact (max_eq_right (not_lt.mp hab)).symm
         dsimp only at h1 h2 hne ⊢
         have n1 := (show ∀ t : ℝ, t ≠ 0 → ¬ Num.eq t (0 : ℝ) from fun t h => by simpa [num_eq] using h) _ h1
         have n2 := (show ∀ t : ℝ, t ≠ 0 → ¬ Num.eq t (0 : ℝ) from fun t h => by simpa [num_eq] using h) _ h2
         simp only [if_pos n1, if_pos n2, standard_parallel]
         num_goal
         exact ⟨_, _, _, _, _, key _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl hne⟩)

end ProjModel.Gen.projections.imw_p
