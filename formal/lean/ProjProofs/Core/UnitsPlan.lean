import ProjProofs.LemmasC
import ProjProofs.Core.Plan
import ProjModel.Gen.projections.conversions.s02
import ProjModel.Gen.engine.plan.s02

/-! # The affine form of a pipeline step, and `push` … `pop` run by the plan -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.engine.plan

open LotC ProjModel.Gen.projections.conversions

/-- `Affine::scale` multiplies the two horizontal components by one factor, the height by another, not the time. -/
theorem Affine.scale_apply (xy z : ℝ) (c : Gen.engine.Coord ℝ) :
    (Affine.scale xy z).apply c = ⟨c.x * xy, c.y * xy, c.z * z, c.t⟩ := by
  have o : (1.0 : ℝ) = 1 := by norm_num
  have h : (Affine.scale xy z).shape = .InPlace := by
    simp [Affine.scale, Affine.new, Rs.idx, id_run, id_pure]
  have hm : (Affine.scale xy z).mul = #[xy, xy, z, 1.0] := by
    simp [Affine.scale, Affine.new, id_run, id_pure]
  unfold Affine.apply
  simp only [h, hm, id_run, id_pure]
  simp [Rs.idx, o]

/-- Reading a component after writing one: the written value at that place, the old one elsewhere. -/
theorem axis_of_set_axis (α : Type) [Num α] (c : Gen.engine.Coord α) (v : α) (i j : ℤ) (i0 : 0 ≤ i) (i4 : i < 4)
    (j0 : 0 ≤ j) (j4 : j < 4) : axis_of (set_axis c i v) j = if j = i then v else axis_of c j := by
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals rfl

/-- `+proj=push`, then `+proj=set`, then `+proj=pop` of the same components, as the plan runs them: the saved
components come back, the others keep what `set` wrote, and the stacks end as they began. -/
theorem run_push_set_pop (a0 a1 a2 a3 : Bool) (s : Gen.projections.conversions.Set ℝ) (c : Gen.engine.Coord ℝ)
    (s0 s1 s2 s3 : Array ℝ) :
    run_in_pipeline #[.Forward (PushPop.mk #[a0, a1, a2, a3] .Push).toStep, .Forward s.toStep,
        .Forward (PushPop.mk #[a0, a1, a2, a3] .Pop).toStep] c ⟨#[s0, s1, s2, s3]⟩ =
      .ok (⟨if a0 then c.x else (s.apply c).x, if a1 then c.y else (s.apply c).y, if a2 then c.z else (s.apply c).z,
        if a3 then c.t else (s.apply c).t⟩, ⟨#[s0, s1, s2, s3]⟩) := by
  have push : ∀ (d : Gen.engine.Coord ℝ) st, (PushPop.mk #[a0, a1, a2, a3] .Push).toStep.forward_in_pipeline d st =
      .ok (apply_stack #[a0, a1, a2, a3] d st .Push) := fun _ _ => rfl
  have pop : ∀ (d : Gen.engine.Coord ℝ) st, (PushPop.mk #[a0, a1, a2, a3] .Pop).toStep.forward_in_pipeline d st =
      .ok (apply_stack #[a0, a1, a2, a3] d st .Pop) := fun _ _ => rfl
  have set : ∀ (d : Gen.engine.Coord ℝ) (st : Gen.engine.PipelineStack ℝ),
      s.toStep.forward_in_pipeline d st = .ok (s.apply d, st) := fun _ _ => rfl
  have h : (apply_stack #[a0, a1, a2, a3] c ⟨#[s0, s1, s2, s3]⟩ .Push).1 = c ∧
      apply_stack #[a0, a1, a2, a3] (s.apply c) (apply_stack #[a0, a1, a2, a3] c ⟨#[s0, s1, s2, s3]⟩ .Push).2 .Pop =
        (⟨if a0 then c.x else (s.apply c).x, if a1 then c.y else (s.apply c).y, if a2 then c.z else (s.apply c).z,
          if a3 then c.t else (s.apply c).t⟩, ⟨#[s0, s1, s2, s3]⟩) := by
    generalize s.apply c = q
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
      simp [apply_stack, Gen.engine.PipelineStack.push_axis, Gen.engine.PipelineStack.pop_axis, Rs.setIdx, id_bind]
  obtain ⟨h1, h2⟩ := h
  unfold run_in_pipeline
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, push, pop, set, h1, h2, bind, Except.bind, pure,
    Except.pure]

end ProjModel.Gen.engine.plan
