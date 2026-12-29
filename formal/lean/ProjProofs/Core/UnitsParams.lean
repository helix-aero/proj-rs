import ProjProofs.LemmasC
import ProjModel.Gen.projections.affine.s02
import ProjModel.Gen.projections.conversions.s02
import ProjModel.Gen.engine.plan.s02

/-! # Which parameter goes where in `affine`, and which push/pop plans the planner calls balanced -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.affine

open LotC

/-- Every entry of a built `affine` comes from its own key: the diagonal and `tscale` default to 1. -/
theorem affine_from_entries (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (a : Affine ℝ) (h : affine_from p f = .ok a) :
    diagonal p "s11" 1 = .ok a.forward.s11 ∧ term p "s12" = .ok a.forward.s12 ∧ term p "s13" = .ok a.forward.s13 ∧
    term p "s21" = .ok a.forward.s21 ∧ diagonal p "s22" 1 = .ok a.forward.s22 ∧ term p "s23" = .ok a.forward.s23 ∧
    term p "s31" = .ok a.forward.s31 ∧ term p "s32" = .ok a.forward.s32 ∧ diagonal p "s33" 1 = .ok a.forward.s33 ∧
    diagonal p "tscale" 1 = .ok a.forward.tscale ∧ term p "xoff" = .ok a.off.x ∧ term p "yoff" = .ok a.off.y ∧
    term p "zoff" = .ok a.off.z ∧ term p "toff" = .ok a.off.t := by
  have o : (1.0 : ℝ) = 1 := by norm_num
  unfold affine_from at h
  simp only [bind, Except.bind, pure, Except.pure, Coeffs.identity, o] at h
  repeat' (split at h; · cases h)
  cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

end ProjModel.Gen.projections.affine

namespace ProjModel.Gen.engine.plan

open LotC ProjModel.Gen.projections.conversions

/-- The planner accepts `push` … `pop` of the same components, and refuses a lone `push` or a lone `pop` of any
selected component. -/
theorem stack_balanced_push_pop (a0 a1 a2 a3 : Bool) :
    stack_balanced (α := ℝ) #[.Forward (PushPop.mk #[a0, a1, a2, a3] .Push).toStep,
        .Forward (PushPop.mk #[a0, a1, a2, a3] .Pop).toStep] = true ∧
      stack_balanced (α := ℝ) #[.Forward (PushPop.mk #[a0, a1, a2, a3] .Pop).toStep] = !(a0 || a1 || a2 || a3) ∧
      stack_balanced (α := ℝ) #[.Forward (PushPop.mk #[a0, a1, a2, a3] .Push).toStep] = !(a0 || a1 || a2 || a3) := by
  have need (r : Role) : (PushPop.mk #[a0, a1, a2, a3] r).toStep.needs_pipeline_stack (α := ℝ) =
      (a0 || a1 || a2 || a3) := by
    show (#[a0, a1, a2, a3].any fun s => s) = _
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> simp [← Array.any_toList]
  have opu : (PushPop.mk #[a0, a1, a2, a3] .Push).toStep.stack_op (α := ℝ) false =
      some ⟨#[a0, a1, a2, a3], true⟩ := rfl
  have opo : (PushPop.mk #[a0, a1, a2, a3] .Pop).toStep.stack_op (α := ℝ) false =
      some ⟨#[a0, a1, a2, a3], false⟩ := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    unfold stack_balanced <;>
    simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, need, opu, opo] <;>
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

end ProjModel.Gen.engine.plan
