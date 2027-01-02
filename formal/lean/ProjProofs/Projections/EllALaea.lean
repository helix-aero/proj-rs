import ProjProofs.Projections.Laea
import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.laea.s02

/-! # `laea` on the ellipsoid, equatorial aspect: what `build` stores, and the round trip for it -/

namespace ProjModel.Gen.projections.laea

open Real LemmasB

/-- The equatorial aspect of the ellipsoid does not depend on `cosb1`. -/
theorem Laea.equator_cosb1_unused (o : Laea ℝ) (hm : o.mode = .Equator) (he : o.ellips = true) (c : ℝ) :
    Laea.forward { o with cosb1 := c } = Laea.forward o ∧ Laea.inverse { o with cosb1 := c } = Laea.inverse o := by
  constructor
  · funext lam phi
    unfold Laea.forward Laea.forward_ellipsoid
    simp only [he, hm]
    rfl
  · funext x y
    unfold Laea.inverse Laea.inverse_ellipsoid
    simp only [he, hm]
    rfl

theorem authalic_q_one_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) :
    0 < Gen.projmath.authalic_q 1 e (1 - e * e) := by
  have hee : e * e < 1 := by nlinarith
  unfold Gen.projmath.authalic_q
  simp only [Id.run, bind, pure]
  num_goal
  simp only [mul_one, show (1.0 : ℝ) = 1 by norm_num, show (1.0e-7 : ℝ) = 1e-7 by norm_num,
    show (0.0 : ℝ) = 0 by norm_num, show (2.0 : ℝ) = 2 by norm_num]
  split
  · rename_i h
    have he : 0 < e := lt_of_lt_of_le (by norm_num) h
    have hd : (0 : ℝ) < 1 - e * e := by linarith
    rw [if_neg hd.ne']
    refine mul_pos hd ?_
    have a := Gen.projmath.atanh_near (x := e) (by rwa [abs_of_pos he])
    have b : 0 ≤ artanh e := artanh_nonneg h0
    have c : -(2e-14) ≤ Gen.projmath.atanh e / e := by
      rw [le_div_iff₀ he]
      have := (abs_le.mp a).1
      nlinarith
    have d : 1 ≤ 1 / (1 - e * e) := by rw [le_div_iff₀ hd]; nlinarith
    have : (2e-14 : ℝ) < 1 := by norm_num
    linarith
  · norm_num

/-- `+proj=laea +lat_0=0` on an ellipsoid: the constants of the kernel built. -/
theorem build_equator (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es ≠ 0)
    (hee : frame.earth.es = frame.earth.e * frame.earth.e) (e0 : 0 ≤ frame.earth.e) (e1 : frame.earth.e < 1)
    (hp : frame.phi0 = 0) :
    ∃ o : Laea ℝ, (build "laea" params frame =
          .ok (some (Gen.engine.classic_step frame (Laea.toKernel o))) ∨
        build "laea" params frame = .ok (some (Gen.engine.classic_step_batch frame (Laea.toKernel o) default))) ∧
      o.mode = .Equator ∧ o.ellips = true ∧ o.sinb1 = 0 ∧ 0 < o.qp ∧ 0 < o.rq ∧ 0 < o.dd ∧
      o.xmf = o.rq * o.dd ∧ o.ymf = o.rq / o.dd := by
  have hq := authalic_q_one_pos e0 e1
  rw [← hee] at hq
  have hr : 0 < √(1 / 2 * Gen.projmath.authalic_q 1 frame.earth.e (1 - frame.earth.es)) :=
    sqrt_pos.mpr (by linarith)
  have hz : ¬ |(0 : ℝ) - π / 2| < 1e-10 := by
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    have := pi_gt_three
    norm_num; linarith
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, Gen.ellipsoid.Ellipsoid.es',
    Gen.ellipsoid.Ellipsoid.e', Gen.ellipsoid.Ellipsoid.one_es]
  num_goal
  simp only [hp, abs_zero, fracPi2_real, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, hz,
    show (0 : ℝ) < 1e-10 by norm_num, show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num,
    show (0.5 : ℝ) = 1 / 2 by norm_num, hes, not_false_eq_true, decide_true, ite_true, ite_false]
  split
  · refine ⟨_, Or.inr rfl, ?_⟩
    refine ⟨rfl, rfl, rfl, hq, hr, one_div_pos.mpr hr, ?_, ?_⟩
    · exact (mul_one_div_cancel hr.ne').symm
    · dsimp only
      rw [div_div_eq_mul_div, div_one, mul_self_sqrt (by linarith)]
  · refine ⟨_, Or.inl rfl, ?_⟩
    refine ⟨rfl, rfl, rfl, hq, hr, one_div_pos.mpr hr, ?_, ?_⟩
    · exact (mul_one_div_cancel hr.ne').symm
    · dsimp only
      rw [div_div_eq_mul_div, div_one, mul_self_sqrt (by linarith)]

/-- The equatorial round trip for the constants of `build`: longitude exact, latitude the authalic inverse of the
authalic latitude. -/
theorem Laea.equator_round_trip (o : Laea ℝ) (hm : o.mode = .Equator) (he : o.ellips = true) (hs : o.sinb1 = 0)
    (hq : 0 < o.qp) (hr : 0 < o.rq) (hd : 0 < o.dd) (hx : o.xmf = o.rq * o.dd) (hy : o.ymf = o.rq / o.dd)
    (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hβ : |Laea.beta o phi| < π / 2)
    (far : EPS10 ≤ √((x / o.dd) ^ 2 + (y * o.dd) ^ 2)) (ok : Laea.forward o lam phi = .ok (x, y)) :
    Laea.inverse o x y = .ok (lam, o.lat phi) := by
  obtain ⟨a, b⟩ := Laea.equator_cosb1_unused o hm he 1
  have hb : Laea.BuiltEllipsoid { o with cosb1 := 1 } 0 :=
    ⟨he, hq, fun _ => ⟨by rw [abs_zero]; positivity, by rw [sin_zero]; exact hs, cos_zero.symm, hd, hr, hx, hy⟩,
      fun _ => rfl⟩
  have h := Laea.ellipsoid_oblique { o with cosb1 := 1 } 0 hb (Or.inr hm) lam phi x y h1 h2 hβ far
    (by rw [a]; exact ok)
  rw [b] at h
  exact h

end ProjModel.Gen.projections.laea
