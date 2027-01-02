import ProjProofs.Projections.Laea
import ProjModel.Gen.projections.laea.s02

/-! # `laea` on the sphere: what `build` stores -/

namespace ProjModel.Gen.projections.laea

open Real LemmasB

/-- `+proj=laea` on the sphere: the kernel built satisfies `Laea.BuiltSphere`, the hypothesis of the spherical round
trips. -/
theorem build_sphere (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es = 0)
    (hp : |frame.phi0| ≤ π / 2) :
    ∃ o : Laea ℝ, (build "laea" params frame = .ok (some (Gen.engine.classic_step frame (Laea.toKernel o))) ∨
        build "laea" params frame = .ok (some (Gen.engine.classic_step_batch frame (Laea.toKernel o) default))) ∧
      o.BuiltSphere ∧ o.phi0 = frame.phi0 := by
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, Gen.ellipsoid.Ellipsoid.es']
  num_goal
  simp only [hes, show (0.0 : ℝ) = 0 by norm_num, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
    Bool.false_and, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real]
  by_cases hpole : |(|frame.phi0|) - π / 2| < 1e-10
  · simp only [if_pos hpole]
    by_cases hs : frame.phi0 < 0
    · simp only [if_pos hs]
      split
      all_goals
        refine ⟨_, by first | exact Or.inl rfl | exact Or.inr rfl, ⟨rfl, fun h => Mode.noConfusion h⟩, rfl⟩
    · simp only [if_neg hs]
      split
      all_goals
        refine ⟨_, by first | exact Or.inl rfl | exact Or.inr rfl, ⟨rfl, fun h => Mode.noConfusion h⟩, rfl⟩
  · simp only [if_neg hpole]
    by_cases he : |frame.phi0| < 1e-10
    · simp only [if_pos he]
      split
      all_goals
        refine ⟨_, by first | exact Or.inl rfl | exact Or.inr rfl, ⟨rfl, fun h => Mode.noConfusion h⟩, rfl⟩
    · simp only [if_neg he]
      have hlt : |frame.phi0| < π / 2 :=
        lt_of_le_of_ne hp fun e => hpole (by rw [e, sub_self, abs_zero]; norm_num)
      split
      all_goals
        refine ⟨_, by first | exact Or.inl rfl | exact Or.inr rfl, ⟨rfl, fun _ => ⟨hlt, rfl, rfl⟩⟩, rfl⟩

end ProjModel.Gen.projections.laea
