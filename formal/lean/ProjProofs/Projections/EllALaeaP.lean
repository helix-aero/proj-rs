import ProjProofs.Projections.Laea
import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.laea.s02

/-! # `laea` on the ellipsoid, polar aspects: what `build` stores -/

namespace ProjModel.Gen.projections.laea

open Real LemmasB

theorem qp_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) : 0 < Gen.projmath.authalic_q 1 e (1 - e * e) := by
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

/-- `+proj=laea +lat_0=±90` on an ellipsoid: the kernel built satisfies `Laea.BuiltEllipsoid`, the hypothesis of
`Laea.ellipsoid_polar`. -/
theorem build_polar (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es ≠ 0)
    (hee : frame.earth.es = frame.earth.e * frame.earth.e) (e0 : 0 ≤ frame.earth.e) (e1 : frame.earth.e < 1)
    (hp : |frame.phi0| = π / 2) :
    ∃ o : Laea ℝ, (build "laea" params frame = .ok (some (Gen.engine.classic_step frame (Laea.toKernel o))) ∨
        build "laea" params frame = .ok (some (Gen.engine.classic_step_batch frame (Laea.toKernel o) default))) ∧
      o.BuiltEllipsoid 0 ∧ o.mode = (if frame.phi0 < 0 then .South else .North) := by
  have hq := qp_pos e0 e1
  rw [← hee] at hq
  have hz : |π / 2 - π / 2| < 1e-10 := by rw [sub_self, abs_zero]; norm_num
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, Gen.ellipsoid.Ellipsoid.es',
    Gen.ellipsoid.Ellipsoid.e', Gen.ellipsoid.Ellipsoid.one_es]
  num_goal
  simp only [hp, fracPi2_real, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, if_pos hz,
    show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num, hes, not_false_eq_true, decide_true, ite_true]
  by_cases hs : frame.phi0 < 0
  all_goals
    first | simp only [if_pos hs] | simp only [if_neg hs]
    split
    all_goals
      refine ⟨_, by first | exact Or.inl rfl | exact Or.inr rfl,
        ⟨rfl, hq, fun h => h.elim (fun a => Mode.noConfusion a) (fun a => Mode.noConfusion a),
          fun h => Mode.noConfusion h⟩, rfl⟩

end ProjModel.Gen.projections.laea
