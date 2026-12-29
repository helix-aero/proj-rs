import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.gie_api.s01
import ProjModel.Gen.engine.s02

/-! # `gie_api.rs`: the range check, the step away from the poles, the numerical derivatives, the distance -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.gie_api

open LotC Real
open ProjModel.Gen.engine (TransformError Coord Operation)

theorem BoundsF.fracPi2_eq : (Rs.fracPi2 : ℝ) = π / 2 := by
  show π / (2.0 : ℝ) = π / 2
  norm_num

/-- `proj_factors` refuses exactly a latitude more than 1e-12 beyond a pole, or a longitude beyond 10 radians. -/
theorem BoundsF.check_factor_range_iff (lon lat : ℝ) :
    (check_factor_range lon lat = .ok () ↔ |lat| - π / 2 ≤ 1.0e-12 ∧ |lon| ≤ 10) ∧
    (check_factor_range lon lat = .error .InvalidCoord ↔ ¬ (|lat| - π / 2 ≤ 1.0e-12 ∧ |lon| ≤ 10)) := by
  have t : (10.0 : ℝ) = 10 := by norm_num
  have e : check_factor_range lon lat
      = if (1.0e-12 : ℝ) < |lat| - π / 2 ∨ 10 < |lon| then .error .InvalidCoord else .ok () := by
    unfold check_factor_range FACTOR_EPS
    rw [BoundsF.fracPi2_eq, t]
    rfl
  rw [e]
  split_ifs with h
  · refine ⟨⟨fun c => (nomatch c), fun c => ?_⟩, ⟨fun _ c => ?_, fun _ => rfl⟩⟩
    all_goals rcases h with h | h <;> linarith [c.1, c.2]
  · rw [not_or, not_lt, not_lt] at h
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, ⟨fun c => (nomatch c), fun c => absurd h c⟩⟩

theorem BoundsF.inside_pole_eq (lat h : ℝ) :
    inside_pole lat h = if |lat| ≤ π / 2 - h then lat else if lat < 0 then -(π / 2 - h) else π / 2 - h := by
  unfold inside_pole
  rw [BoundsF.fracPi2_eq, show (0.0 : ℝ) = 0 by norm_num]
  rfl

/-- The latitude the factors are taken at is a whole step inside both poles, and is the latitude given when that
one already was. -/
theorem BoundsF.inside_pole_spec (lat h : ℝ) (h1 : h ≤ π / 2) :
    |inside_pole lat h| ≤ π / 2 - h ∧ (|lat| ≤ π / 2 - h → inside_pole lat h = lat) ∧
      (0 ≤ lat → 0 ≤ inside_pole lat h) ∧ (lat < 0 → inside_pole lat h < 0 ∨ h = π / 2) := by
  have c : 0 ≤ π / 2 - h := by linarith
  rw [BoundsF.inside_pole_eq]
  refine ⟨?_, fun a => if_pos a, fun a => ?_, fun a => ?_⟩
  · split_ifs with p q
    · exact p
    · rw [abs_neg, abs_of_nonneg c]
    · rw [abs_of_nonneg c]
  · split_ifs with p q
    · exact a
    · linarith
    · exact c
  · split_ifs with p
    · exact Or.inl a
    · rcases c.lt_or_eq with c | c
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

/-- The stencil is refused exactly when one of its two latitudes is beyond a pole. -/
theorem BoundsF.pj_deriv_refused (lam phi h : ℝ) (f : ℝ → ℝ → Except TransformError (ℝ × ℝ))
    (hp : π / 2 < |phi + h| ∨ (π / 2 < |phi + h - 2 * h| ∧ ∃ v, f (lam + h) (phi + h) = .ok v)) :
    pj_deriv lam phi h f = .error .OutsideDomain := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold pj_deriv
  simp only [BoundsF.fracPi2_eq, two, num_abs, num_add, num_sub, num_mul, num_gt]
  by_cases a : π / 2 < |phi + h|
  · simp only [a, if_true, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · rcases hp with hp | ⟨b, v, hv⟩
    · exact absurd hp a
    simp only [a, if_false, hv, b, if_true, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- With an image everywhere and both latitudes within the poles, `pj_deriv` is the mean of the two central
differences: `[dx/dlam, dy/dphi, dx/dphi, dy/dlam]`. -/
theorem BoundsF.pj_deriv_central (lam phi h : ℝ) (X Y : ℝ → ℝ → ℝ) (h1 : |phi + h| ≤ π / 2)
    (h2 : |phi - h| ≤ π / 2) :
    pj_deriv lam phi h (fun l p => .ok (X l p, Y l p)) = .ok #[
      (X (lam + h) (phi + h) + X (lam + h) (phi - h) - X (lam - h) (phi - h) - X (lam - h) (phi + h)) / (4 * h),
      (Y (lam + h) (phi + h) - Y (lam + h) (phi - h) - Y (lam - h) (phi - h) + Y (lam - h) (phi + h)) / (4 * h),
      (X (lam + h) (phi + h) - X (lam + h) (phi - h) - X (lam - h) (phi - h) + X (lam - h) (phi + h)) / (4 * h),
      (Y (lam + h) (phi + h) + Y (lam + h) (phi - h) - Y (lam - h) (phi - h) - Y (lam - h) (phi + h)) / (4 * h)] := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  have e1 : phi + h - 2 * h = phi - h := by ring
  have e2 : lam + h - 2 * h = lam - h := by ring
  have e3 : phi - h + 2 * h = phi + h := by ring
  have e4 : (2 : ℝ) * (2 * h) = 4 * h := by ring
  unfold pj_deriv
  simp only [BoundsF.fracPi2_eq, two, num_abs, num_add, num_sub, num_mul, num_div, num_gt, e1, e2, e3, e4,
    not_lt.mpr h1, not_lt.mpr h2, if_false, bind, Except.bind, pure, Except.pure]

/-- On a map that is quadratic in longitude and latitude, the four numbers are the exact partial derivatives:
the truncation error of the stencil starts at the third degree. -/
theorem BoundsF.pj_deriv_quadratic (lam phi h a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℝ) (hh : h ≠ 0)
    (h1 : |phi + h| ≤ π / 2) (h2 : |phi - h| ≤ π / 2) :
    pj_deriv lam phi h (fun l p => .ok (a0 + a1 * l + a2 * p + a3 * l ^ 2 + a4 * l * p + a5 * p ^ 2,
      b0 + b1 * l + b2 * p + b3 * l ^ 2 + b4 * l * p + b5 * p ^ 2))
    = .ok #[a1 + 2 * a3 * lam + a4 * phi, b2 + b4 * lam + 2 * b5 * phi,
        a2 + a4 * lam + 2 * a5 * phi, b1 + 2 * b3 * lam + b4 * phi] := by
  rw [BoundsF.pj_deriv_central lam phi h (fun l p => a0 + a1 * l + a2 * p + a3 * l ^ 2 + a4 * l * p + a5 * p ^ 2)
    (fun l p => b0 + b1 * l + b2 * p + b3 * l ^ 2 + b4 * l * p + b5 * p ^ 2) h1 h2]
  congr 1
  congr 1
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
    List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩ <;> field_simp <;> ring

/-- `proj_xy_dist` is a distance of the plane: height and time do not count. -/
theorem BoundsF.xy_dist_spec (a b c : Coord ℝ) :
    xy_dist a b = xy_dist b a ∧ (xy_dist a b = 0 ↔ a.x = b.x ∧ a.y = b.y) ∧
      xy_dist a c ≤ xy_dist a b + xy_dist b c := by
  have d : ∀ p q : Coord ℝ, xy_dist p q = dist (⟨p.x, p.y⟩ : ℂ) ⟨q.x, q.y⟩ := by
    intro p q
    rw [Complex.dist_eq_re_im]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [d, d, dist_comm]
  · rw [d, dist_eq_zero, Complex.ext_iff]
  · rw [d, d, d]; exact dist_triangle _ _ _

/-- `Operation::factors_in_metres` refuses an out-of-range point before anything is computed. -/
theorem BoundsF.factors_in_metres_refused (op : Operation ℝ) (lon lat m : ℝ)
    (h : ¬ (|lat| - π / 2 ≤ 1.0e-12 ∧ |lon| ≤ 10)) :
    Operation.factors_in_metres op lon lat m = .error .InvalidCoord := by
  unfold Operation.factors_in_metres
  rw [(BoundsF.check_factor_range_iff lon lat).2.mpr h]
  rfl

theorem BoundsF.unit_factors_refused (u : Gen.engine.UnitProjection ℝ) (lon lat : ℝ)
    (h : ¬ (|lat| - π / 2 ≤ 1.0e-12 ∧ |lon| ≤ 10)) : unit_factors u lon lat = .error .InvalidCoord := by
  unfold unit_factors
  rw [(BoundsF.check_factor_range_iff lon lat).2.mpr h]
  rfl

end ProjModel.Gen.gie_api
