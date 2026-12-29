import ProjProofs.LemmasC
import ProjModel.Gen.projections.conversions.s02

/-! # `push`, `pop` and `set` as pipeline steps -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.conversions

open LotC

/-- The planner's description of the step agrees with what the step does, both ways. -/
theorem stack_op_matches (α : Type) [Num α] (p : PushPop) (inv : Bool) :
    ∃ op, p.stack_op (α := α) inv = some op ∧ op.axes = p.axes ∧
      (op.push = true ↔ PushPop.act (α := α) p.role (if inv then .Inverse else .Forward) = .Push) := by
  obtain ⟨axes, r⟩ := p
  cases r <;> cases inv <;> exact ⟨_, rfl, rfl, by simp [PushPop.act, Gen.engine.plan.StackOp.new]⟩

/-- `+proj=push` then, after any change of the point, `+proj=pop` with the same components: the selected
components are those of the first point, the others those of the second, and the stacks are as before. -/
theorem push_then_pop (α : Type) [Num α] (a0 a1 a2 a3 : Bool) (c d : Gen.engine.Coord α) (s0 s1 s2 s3 : Array α) :
    ∃ s, (PushPop.mk #[a0, a1, a2, a3] .Push).forward_in_pipeline c ⟨#[s0, s1, s2, s3]⟩ = .ok (c, s) ∧
      (PushPop.mk #[a0, a1, a2, a3] .Pop).forward_in_pipeline d s =
        .ok (⟨if a0 then c.x else d.x, if a1 then c.y else d.y, if a2 then c.z else d.z, if a3 then c.t else d.t⟩,
          ⟨#[s0, s1, s2, s3]⟩) := by
  have h : ∀ (p q : Gen.engine.Coord α), (apply_stack #[a0, a1, a2, a3] p ⟨#[s0, s1, s2, s3]⟩ .Push).1 = p ∧
      apply_stack #[a0, a1, a2, a3] q (apply_stack #[a0, a1, a2, a3] p ⟨#[s0, s1, s2, s3]⟩ .Push).2 .Pop =
        (⟨if a0 then p.x else q.x, if a1 then p.y else q.y, if a2 then p.z else q.z, if a3 then p.t else q.t⟩,
          ⟨#[s0, s1, s2, s3]⟩) := by
    intro p q
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
      simp [apply_stack, Gen.engine.PipelineStack.push_axis, Gen.engine.PipelineStack.pop_axis, Rs.setIdx, id_bind]
  obtain ⟨h1, h2⟩ := h c d
  have e (r : Role) (q : Gen.engine.Coord α) (s : Gen.engine.PipelineStack α) :
      (PushPop.mk #[a0, a1, a2, a3] r).forward_in_pipeline q s =
        .ok (apply_stack #[a0, a1, a2, a3] q s (PushPop.act (α := α) r .Forward)) := rfl
  have u : PushPop.act (α := α) .Push .Forward = .Push := rfl
  have v : PushPop.act (α := α) .Pop .Forward = .Pop := rfl
  refine ⟨(apply_stack #[a0, a1, a2, a3] c ⟨#[s0, s1, s2, s3]⟩ .Push).2, ?_, ?_⟩
  · rw [e, u]
    exact congrArg Except.ok (Prod.ext h1 rfl)
  · rw [e, v]
    exact congrArg Except.ok h2

theorem optional_number_ok (α : Type) [Num α] (p : Gen.engine.Params) (key : String) (r : Option α)
    (h : optional_number (α := α) p key = .ok r) : r.isSome = Gen.engine.Params.flag (α := α) p key := by
  unfold optional_number at h
  cases hf : Gen.engine.Params.flag (α := α) p key
  · simp [hf, pure, Except.pure] at h
    simp [← h]
  · simp only [hf, not_true, if_false, bind, Except.bind, pure, Except.pure] at h
    cases hn : Gen.engine.Params.number (α := α) p key with
    | error e => simp [hn] at h
    | ok v =>
      simp [hn] at h
      simp [← h]

/-- The built `set` overrides component `i` exactly when `+v_i` is present. -/
theorem set_create_present (α : Type) [Num α] (p : Gen.engine.Params) (s : Set α) (h : Set.create (α := α) p = .ok s) :
    ∃ v0 v1 v2 v3, s.values = #[v0, v1, v2, v3] ∧
      v0.isSome = Gen.engine.Params.flag (α := α) p "v_1" ∧ v1.isSome = Gen.engine.Params.flag (α := α) p "v_2" ∧
      v2.isSome = Gen.engine.Params.flag (α := α) p "v_3" ∧ v3.isSome = Gen.engine.Params.flag (α := α) p "v_4" := by
  unfold Set.create at h
  cases h0 : optional_number (α := α) p "v_1" with
  | error e => simp [h0, bind, Except.bind] at h
  | ok v0 =>
  cases h1 : optional_number (α := α) p "v_2" with
  | error e => simp [h0, h1, bind, Except.bind] at h
  | ok v1 =>
  cases h2 : optional_number (α := α) p "v_3" with
  | error e => simp [h0, h1, h2, bind, Except.bind] at h
  | ok v2 =>
  cases h3 : optional_number (α := α) p "v_4" with
  | error e => simp [h0, h1, h2, h3, bind, Except.bind] at h
  | ok v3 =>
  simp only [h0, h1, h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨v0, v1, v2, v3, rfl, optional_number_ok _ _ _ _ h0, optional_number_ok _ _ _ _ h1,
    optional_number_ok _ _ _ _ h2, optional_number_ok _ _ _ _ h3⟩

end ProjModel.Gen.projections.conversions
