import ProjProofs.LemmasB
import ProjModel.Gen.projections.cass.s02

/-! # `cass`: the central meridian and the symmetry -/

namespace ProjModel.Gen.projections.cass

open Real LemmasB

/-- Ellipsoid: on the central meridian the easting is 0 and the northing is the meridian distance from the latitude of
origin, with the cubic term of `+hyperbolic` when asked. -/
theorem Cass.central_meridian (self : Cass ℝ) (m : Gen.projmath.Meridian ℝ) (hs : self.meridian = some m) (phi : ℝ) :
    Cass.forward self 0 phi =
      .ok (0, let d := Gen.projmath.Meridian.forward m phi - self.m0
        if self.hyperbolic = true then
          d - d * d * d / (6 * (1 / (1 - self.es * sin phi * sin phi) * (1 - self.es) *
            √(1 / (1 - self.es * sin phi * sin phi))) * √(1 / (1 - self.es * sin phi * sin phi)))
        else d) := by
  unfold Cass.forward Cass.forward_ellipsoid
  simp only [hs, Option.isNone_some, Bool.false_eq_true, ite_false, Option.getD_some, Id.run, bind, pure, Except.pure]
  num_goal
  simp only [zero_mul, mul_zero, zero_add, add_zero, zero_div, show (1.0 : ℝ) = 1 by norm_num,
    show (6.0 : ℝ) = 6 by norm_num]
  split <;> rfl

/-- `+proj=cass` on the ellipsoid: the point of the central meridian at the latitude of origin goes to `(0, 0)`. -/
theorem build_origin (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es ≠ 0) :
    ∃ o : Cass ℝ, build "cass" params frame =
        .ok (some (Gen.engine.classic_step frame (Cass.toKernel o))) ∧ Cass.forward o 0 frame.phi0 = .ok (0, 0) := by
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind]
  refine ⟨_, rfl, ?_⟩
  have z : ¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' frame.earth) (0.0 : ℝ) := by
    rw [num_eq, show (0.0 : ℝ) = 0 by norm_num]; exact hes
  rw [Cass.central_meridian _ (Gen.projmath.Meridian.new (Gen.ellipsoid.Ellipsoid.n' frame.earth))
    (by dsimp only; erw [if_neg z])]
  dsimp only
  erw [if_neg z]
  simp only [Option.map_some, Option.getD_some, sub_self, mul_zero, zero_mul, zero_div, sub_zero, ite_self]

/-- Both forms are symmetric about the central meridian. -/
theorem Cass.forward_neg (self : Cass ℝ) (lam phi x y : ℝ) (ok : Cass.forward self lam phi = .ok (x, y)) :
    Cass.forward self (-lam) phi = .ok (-x, y) := by
  unfold Cass.forward Cass.forward_ellipsoid at ok ⊢
  cases h : self.meridian with
  | none =>
    simp only [h, Option.isNone_none, ite_true] at ok ⊢
    num_at ok
    num_goal
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨hx, hy⟩ := ok
    rw [sin_neg, cos_neg, mul_neg, arcsin_neg, hx, hy]
    exact ⟨rfl, rfl⟩
  | some m =>
    simp only [h, Option.isNone_some, Bool.false_eq_true, ite_false, Option.getD_some, Id.run, bind, pure,
      Except.pure] at ok ⊢
    num_at ok
    num_goal
    split at ok <;> rename_i hh
    all_goals
      first | rw [if_pos hh] | rw [if_neg hh]
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok ⊢
      generalize (1.0 : ℝ) = k1 at *
      generalize (8.0 : ℝ) = k8 at *
      generalize (6.0 : ℝ) = k6 at *
      generalize (5.0 : ℝ) = k5 at *
      generalize (0.5 : ℝ) = kh at *
      obtain ⟨hx, hy⟩ := ok
      constructor
      · rw [← hx]; ring
      · rw [← hy]; ring

end ProjModel.Gen.projections.cass
