import ProjProofs.Projections.Aeqd
import ProjModel.Gen.projections.aeqd.s02

/-! # `aeqd`: what `build` stores -/

namespace ProjModel.Gen.projections.aeqd

open Real LemmasB

/-- `+proj=aeqd` on the sphere without `+guam`: the kernel built satisfies `Aeqd.BuiltSphere`, the hypothesis of the
round trips, and the aspect is polar only for an origin within `1e-10` of a pole. -/
theorem build_sphere (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (hg : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false) (hes : frame.earth.es = 0)
    (hp : |frame.phi0| ≤ π / 2) :
    ∃ o : Aeqd ℝ, build "aeqd" params frame =
        .ok (some (Gen.engine.classic_step frame (Aeqd.toKernel o))) ∧ o.BuiltSphere ∧ o.phi0 = frame.phi0 ∧
      ((o.mode = .North ∨ o.mode = .South) → |(|frame.phi0|) - π / 2| < 1e-10) := by
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, hg, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [show (0.0 : ℝ) = 0 by norm_num, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real]
  have z' : frame.earth.es' = (0 : ℝ) := hes
  simp only [z', not_true_eq_false, false_and, ite_false, ite_true]
  by_cases hpole : |(|frame.phi0|) - π / 2| < 1e-10
  · by_cases hs : frame.phi0 < 0
    · simp only [if_pos hpole, if_pos hs]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, fun h => Mode.noConfusion h, fun h => Mode.noConfusion h⟩, rfl, fun _ => hpole⟩
    · simp only [if_pos hpole, if_neg hs]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, fun h => Mode.noConfusion h, fun h => Mode.noConfusion h⟩, rfl, fun _ => hpole⟩
  · by_cases he : |frame.phi0| < 1e-10
    · simp only [if_neg hpole, if_pos he]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, fun h => Mode.noConfusion h,
          fun _ => ⟨rfl, rfl⟩⟩, rfl,
        fun h => h.elim (fun a => Mode.noConfusion a) (fun a => Mode.noConfusion a)⟩
    · simp only [if_neg hpole, if_neg he]
      have hlt : |frame.phi0| < π / 2 :=
        lt_of_le_of_ne hp fun e => hpole (by rw [e, sub_self, abs_zero]; norm_num)
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, fun _ => ⟨hlt, rfl, rfl⟩, fun h => Mode.noConfusion h⟩, rfl,
        fun h => h.elim (fun a => Mode.noConfusion a) (fun a => Mode.noConfusion a)⟩

end ProjModel.Gen.projections.aeqd
