import ProjProofs.Core.Infinite
import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.gie_api.s17

/-! # The factors of a projection, by its unit form and by its metres -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Q4Metres

open Gen.engine Gen.gie_api LotC

theorem q4_gate (lat : ℝ) (h : |lat| ≤ Real.pi / 2) : latitude_gate lat = .ok lat := by
  unfold latitude_gate
  rw [ite_eq_left (show Num.abs lat ≤ (Rs.fracPi2 : ℝ) by rw [fracPi2_real]; exact h)]
  rfl

/-- A shift of the longitudes and an offset of the answers change nothing to the four derivatives. -/
theorem q4_deriv (c ox oy lam phi h : ℝ) (hh : 0 ≤ h) (f g : ℝ → ℝ → Except TransformError (ℝ × ℝ))
    (hfg : ∀ l p, |l - lam| ≤ h → |p| ≤ Real.pi / 2 → g l p = (f (l - c) p).bind fun q => .ok (q.1 + ox, q.2 + oy)) :
    pj_deriv lam phi h g = pj_deriv (lam - c) phi h f := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  have a1 : |lam + h - lam| ≤ h := by rw [add_sub_cancel_left, abs_of_nonneg hh]
  have a2 : |lam + h - 2 * h - lam| ≤ h := by
    rw [show lam + h - 2 * h - lam = -h by ring, abs_neg, abs_of_nonneg hh]
  have e1 : lam - c + h = lam + h - c := by ring
  have e2 : lam + h - c - 2 * h = lam + h - 2 * h - c := by ring
  have e3 : phi + h - 2 * h + 2 * h = phi + h := by ring
  unfold pj_deriv
  simp only [two, fracPi2_real, num_abs, num_gt, e1, e2, e3]
  by_cases p1 : |phi + h| > Real.pi / 2
  · rw [ite_eq_left p1, ite_eq_left p1]; rfl
  rw [ite_eq_right p1, ite_eq_right p1]
  have q1 := not_lt.1 p1
  rw [hfg _ _ a1 q1]
  cases f (lam + h - c) (phi + h) with
  | error e => rfl
  | ok v1 =>
  by_cases p2 : |phi + h - 2 * h| > Real.pi / 2
  · simp only [Except.bind, bind, pure, Except.pure, ite_eq_left p2]; rfl
  have q2 := not_lt.1 p2
  simp only [Except.bind, bind, pure, Except.pure, ite_eq_right p2]
  rw [hfg _ _ a1 q2, hfg _ _ a2 q2, hfg _ _ a2 q1]
  cases f (lam + h - c) (phi + h - 2 * h) with
  | error e => rfl
  | ok v2 =>
  cases f (lam + h - 2 * h - c) (phi + h - 2 * h) with
  | error e => rfl
  | ok v3 =>
  cases f (lam + h - 2 * h - c) (phi + h) with
  | error e => rfl
  | ok v4 =>
    simp only [Except.bind]
    congr 2
    congr 1
    · ring
    congr 1
    · ring
    congr 1
    · ring
    congr 1
    ring

/-- The factors of a projection do not depend on the way they are computed: from its unit form, which skips the units, the false origin and the size of the ellipsoid, or from
the metres it gives. -/
theorem q4_factors_two_ways (c : Classic ℝ) (op : Operation ℝ) (hop : op.step = c.toStep) (lon lat : ℝ) (ha : c.frame.earth.a' (α := ℝ) ≠ 0)
    (hu : c.frame.fr_meter * c.frame.to_meter = 1) (hg : c.frame.geoc = false) (hp : c.frame.prepare ≠ .Skip)
    (he : c.frame.factor_es = c.frame.earth.es' (α := ℝ)) (he1 : c.frame.factor_one_es = 1 - c.frame.earth.es' (α := ℝ))
    (h1 : |lon| + 1e-5 ≤ Real.pi) (h2 : |lon - c.frame.from_greenwich - c.frame.lam0| + 1e-5 ≤ Real.pi) :
    op.factors lon lat = op.factors_in_metres lon lat op.output_to_metre := by
  have one : (1.0 : ℝ) = 1 := by norm_num
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have st : (DEFAULT_STEP : ℝ) = 1e-5 := by unfold DEFAULT_STEP; norm_num
  have u : op.unit_projection = c.unit_projection := by unfold Operation.unit_projection; rw [hop]; rfl
  have d : op.distance_ellipsoid = c.distance_ellipsoid := by unfold Operation.distance_ellipsoid; rw [hop]; rfl
  have m : op.output_to_metre = c.frame.to_meter := by unfold Operation.output_to_metre; rw [hop]; rfl
  have fw : ∀ x, op.forward x = c.forward x := by intro x; unfold Operation.forward Operation.refuse_no_place; rw [num_refuse_infinite_then, hop]; rfl
  have key : ∀ l p, |l - lon| ≤ 1e-5 → |p| ≤ Real.pi / 2 →
      (do
        let t ← op.forward { x := l, y := p, z := (0.0 : ℝ), t := (0.0 : ℝ) }
        return ((t.x * c.frame.to_meter) / c.frame.earth.a' (α := ℝ), (t.y * c.frame.to_meter) / c.frame.earth.a' (α := ℝ)) : Except TransformError (ℝ × ℝ)) =
      (c.kernel.forward (l - (c.frame.from_greenwich + c.frame.lam0)) p).bind fun q =>
        .ok (q.1 + c.frame.x0 / c.frame.earth.a' (α := ℝ), q.2 + c.frame.y0 / c.frame.earth.a' (α := ℝ)) := by
    intro l p hl hpp
    have b1 : |l| ≤ Real.pi := by
      have := abs_add_le (l - lon) lon
      rw [sub_add_cancel] at this; linarith
    have b2 : |l - c.frame.from_greenwich - c.frame.lam0| ≤ Real.pi := by
      have := abs_add_le (l - lon) (lon - c.frame.from_greenwich - c.frame.lam0)
      rw [show l - lon + (lon - c.frame.from_greenwich - c.frame.lam0) = l - c.frame.from_greenwich - c.frame.lam0 by ring] at this; linarith
    have pr : prepare_forward c.frame l p = .ok (l - c.frame.from_greenwich - c.frame.lam0, p) := by
      unfold prepare_forward
      simp only [num_isFinite, not_true_eq_false, or_self, ite_false, hp, q4_gate p hpp, hg, Bool.false_eq_true, num_abs, num_pi, num_gt, not_lt.2 b1]
      cases c.frame.over
      · simp only [Bool.false_eq_true, not_false_eq_true, ite_true, LemmasB.adjlon_id b2]; rfl
      · simp only [not_true_eq_false, ite_false]; rfl
    rw [fw]
    unfold Classic.forward
    simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, ite_false, pr]
    rw [show l - (c.frame.from_greenwich + c.frame.lam0) = l - c.frame.from_greenwich - c.frame.lam0 by ring]
    show ((c.kernel.forward (l - c.frame.from_greenwich - c.frame.lam0) p).bind _).bind _ = _
    cases c.kernel.forward (l - c.frame.from_greenwich - c.frame.lam0) p with
    | error e => rfl
    | ok q =>
      show Except.ok _ = Except.ok _
      congr 2
      · show c.frame.fr_meter * (c.frame.earth.a' (α := ℝ) * q.1 + c.frame.x0) * c.frame.to_meter / c.frame.earth.a' (α := ℝ) = _
        rw [show c.frame.fr_meter * (c.frame.earth.a' (α := ℝ) * q.1 + c.frame.x0) * c.frame.to_meter =
          (c.frame.fr_meter * c.frame.to_meter) * (c.frame.earth.a' (α := ℝ) * q.1 + c.frame.x0) by ring, hu, one_mul]
        field_simp
      · show c.frame.fr_meter * (c.frame.earth.a' (α := ℝ) * q.2 + c.frame.y0) * c.frame.to_meter / c.frame.earth.a' (α := ℝ) = _
        rw [show c.frame.fr_meter * (c.frame.earth.a' (α := ℝ) * q.2 + c.frame.y0) * c.frame.to_meter =
          (c.frame.fr_meter * c.frame.to_meter) * (c.frame.earth.a' (α := ℝ) * q.2 + c.frame.y0) by ring, hu, one_mul]
        field_simp
  have lam : (if ¬ (c.frame.over = true) then Gen.angle.adjlon (lon - c.frame.from_greenwich - c.frame.lam0) else lon - c.frame.from_greenwich - c.frame.lam0) =
      lon - (c.frame.from_greenwich + c.frame.lam0) := by
    rw [LemmasB.adjlon_id (by linarith [abs_nonneg (lon - c.frame.from_greenwich - c.frame.lam0)]), ite_self]; ring
  have dv := q4_deriv (c.frame.from_greenwich + c.frame.lam0) (c.frame.x0 / c.frame.earth.a' (α := ℝ)) (c.frame.y0 / c.frame.earth.a' (α := ℝ)) lon
    (inside_pole lat 1e-5) 1e-5 (by norm_num) c.kernel.forward _ key
  unfold Operation.factors
  rw [u, m]
  show unit_factors { frame := c.frame, forward := c.toUnitForward } lon lat = _
  unfold unit_factors Operation.factors_in_metres
  rw [d]
  simp only [Classic.distance_ellipsoid, st, hg, Bool.false_eq_true, ite_false, he, he1, one]
  rw [dv]
  cases check_factor_range lon lat with
  | error e => rfl
  | ok _ =>
    simp only [bind, Except.bind]
    rw [← lam]
    cases c.frame.over <;> rfl

/-- The units, the vertical ones too, and the shift of the heights change nothing to the factors of a projection whose kernel gives metres. -/
theorem q4_factors_without_units (n m : NativeProjected ℝ) (a b : Operation ℝ) (ha : a.step = n.toStep) (hb : b.step = m.toStep) (hf : n.forward_xy = m.forward_xy)
    (he : n.frame.earth = m.frame.earth) (hg : n.frame.from_greenwich = m.frame.from_greenwich) (hn : n.frame.fr_meter * n.frame.to_meter = 1)
    (hm : m.frame.fr_meter * m.frame.to_meter = 1) (lon lat : ℝ) : a.factors lon lat = b.factors lon lat := by
  have way : ∀ (k : NativeProjected ℝ) (op : Operation ℝ), op.step = k.toStep → k.frame.fr_meter * k.frame.to_meter = 1 → op.factors lon lat = (do
      let _ ← check_factor_range lon lat
      let d ← pj_deriv lon (inside_pole lat DEFAULT_STEP) DEFAULT_STEP fun l p => (latitude_gate p).bind fun q =>
        (Except.mapError (TransformError.from_ProjectionError (α := ℝ)) (k.forward_xy (l - k.frame.from_greenwich) q)).bind fun v =>
          .ok (v.east / k.frame.earth.a' (α := ℝ), v.north / k.frame.earth.a' (α := ℝ))
      factors_from_derivatives (Rs.idx d 0) (Rs.idx d 1) (Rs.idx d 2) (Rs.idx d 3) (inside_pole lat DEFAULT_STEP) (k.frame.earth.es' (α := ℝ))
        ((1.0 : ℝ) - k.frame.earth.es' (α := ℝ))) := by
    intro k op h u
    have p : op.unit_projection = none := by unfold Operation.unit_projection; rw [h]; rfl
    have d : op.distance_ellipsoid = k.distance_ellipsoid := by unfold Operation.distance_ellipsoid; rw [h]; rfl
    have t : op.output_to_metre = k.output_to_metre := by unfold Operation.output_to_metre; rw [h]; rfl
    have fw : ∀ x, op.forward x = k.forward x := by intro x; unfold Operation.forward Operation.refuse_no_place; rw [num_refuse_infinite_then, h]; rfl
    unfold Operation.factors
    rw [p]
    show op.factors_in_metres lon lat op.output_to_metre = _
    unfold Operation.factors_in_metres
    rw [d, t]
    simp only [NativeProjected.distance_ellipsoid, NativeProjected.output_to_metre, fw]
    congr 1
    funext _
    congr 1
    congr 1
    funext l q
    unfold NativeProjected.forward
    rw [ite_eq_right (by simp), num_refuse_infinite_then]
    cases latitude_gate q with
    | error e => rfl
    | ok q' =>
      show ((Except.mapError _ (k.forward_xy (l - k.frame.from_greenwich) q')).bind _).bind _ =
        (Except.mapError (TransformError.from_ProjectionError (α := ℝ)) (k.forward_xy (l - k.frame.from_greenwich) q')).bind fun v =>
          .ok (v.east / k.frame.earth.a' (α := ℝ), v.north / k.frame.earth.a' (α := ℝ))
      cases Except.mapError (TransformError.from_ProjectionError (α := ℝ)) (k.forward_xy (l - k.frame.from_greenwich) q') with
      | error e => rfl
      | ok v =>
        show Except.ok (k.frame.fr_meter * v.east * k.frame.to_meter / _, k.frame.fr_meter * v.north * k.frame.to_meter / _) = Except.ok (_, _)
        rw [show k.frame.fr_meter * v.east * k.frame.to_meter = k.frame.fr_meter * k.frame.to_meter * v.east by ring,
          show k.frame.fr_meter * v.north * k.frame.to_meter = k.frame.fr_meter * k.frame.to_meter * v.north by ring, u, one_mul, one_mul]
  rw [way n a ha hn, way m b hb hm, hf, he, hg]

end ProjModel.Q4Metres
