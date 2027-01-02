import ProjProofs.LemmasC
import ProjProofs.Core.Plan
import ProjModel.Gen.engine.s03
import ProjProofs.Core.UnitsStack
import ProjProofs.Projections.Conversions

/-! # A pipeline runs the composite of its steps, stack included -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.engine.plan

open LotC

/-- One entry of a plan, with the coordinate stack of the pipeline. -/
noncomputable def Exec.pointStack : Exec ℝ → Coord ℝ × PipelineStack ℝ →
    Except TransformError (Coord ℝ × PipelineStack ℝ)
  | .Forward s, p => s.forward_in_pipeline p.1 p.2
  | .Inverse s, p => s.inverse_in_pipeline p.1 p.2
  | .Affine a, p => .ok (a.apply p.1, p.2)

theorem run_in_pipeline_eq (p : Array (Exec ℝ)) (c : Coord ℝ) (st : PipelineStack ℝ) :
    run_in_pipeline p c st = p.toList.foldlM (fun q e => e.pointStack q) (c, st) := by
  unfold run_in_pipeline
  simp only [← Array.forIn_toList]
  induction p.toList generalizing c st with
  | nil => rfl
  | cons e l ih =>
    rw [List.forIn_cons, List.foldlM_cons]
    cases e with
    | Forward s =>
      simp only [Exec.pointStack]
      cases s.forward_in_pipeline c st with
      | error e => rfl
      | ok d => exact ih d.1 d.2
    | Inverse s =>
      simp only [Exec.pointStack]
      cases s.inverse_in_pipeline c st with
      | error e => rfl
      | ok d => exact ih d.1 d.2
    | Affine a => exact ih _ _

theorem run_in_pipeline_push (p : Array (Exec ℝ)) (e : Exec ℝ) (c : Coord ℝ) (st : PipelineStack ℝ) :
    run_in_pipeline (p.push e) c st = (run_in_pipeline p c st >>= e.pointStack) := by
  rw [run_in_pipeline_eq, run_in_pipeline_eq, Array.toList_push, List.foldlM_append]
  congr 1
  funext d
  simp

/-- One step of a pipeline with its stack, in the direction the chain asks for. -/
def stepStack (inverse_chain : Bool) (p : Coord ℝ × PipelineStack ℝ) (s : PipeStep ℝ) :
    Except TransformError (Coord ℝ × PipelineStack ℝ) :=
  if s.inverted ≠ inverse_chain then s.inner.inverse_in_pipeline p.1 p.2 else s.inner.forward_in_pipeline p.1 p.2

/-- The contract of `Step::affine` for a step run inside a pipeline with a stack: it leaves the stack alone. -/
def FaithfulStack (s : Step ℝ) : Prop :=
  ∀ inv a, s.affine inv = some a → a.Good ∧ ∀ c st,
    (if inv = true then s.inverse_in_pipeline c st else s.forward_in_pipeline c st) = .ok (a.apply c, st)

theorem flush_run_in_pipeline (out : Array (Exec ℝ)) (pending : Option (Affine ℝ)) (c : Coord ℝ)
    (st : PipelineStack ℝ) :
    run_in_pipeline (flush out pending) c st = (run_in_pipeline out c st >>= fun d =>
      .ok ((match pending with | some a => a.apply d.1 | none => d.1), d.2)) := by
  have bind_ok (x : Except TransformError (Coord ℝ × PipelineStack ℝ)) : (x >>= fun d => .ok d) = x := by
    cases x <;> rfl
  unfold flush
  cases pending with
  | none => simp only [Option.filter]; exact (bind_ok _).symm
  | some a =>
    simp only [Option.filter]
    by_cases h : a.beq Affine.IDENTITY = false
    · simp only [h, decide_true, if_true]
      exact run_in_pipeline_push _ _ _ _
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      have : ∀ d, a.apply d = d := a.identity_apply (by simpa using h)
      simp only [this]
      exact (bind_ok _).symm

/-- The merged plan of a pipeline that keeps a stack gives, at every point and from every stack, the same point,
the same stack and the same error as running every step in turn. -/
theorem plan_correct_stack (steps : Array (PipeStep ℝ)) (inverse_chain : Bool)
    (hf : ∀ s ∈ steps, FaithfulStack s.inner) (c : Coord ℝ) (st : PipelineStack ℝ) :
    run_in_pipeline (plan steps inverse_chain) c st =
      (ordered steps inverse_chain).toList.foldlM (stepStack inverse_chain) (c, st) := by
  unfold plan
  simp only [id_bind]
  rw [show (if inverse_chain = true then steps.reverse.filter fun s => !s.omit_inv else steps.filter fun s => !s.omit_fwd) =
    ordered steps inverse_chain from rfl]
  have hf' : ∀ s ∈ (ordered steps inverse_chain).toList, FaithfulStack s.inner := by
    intro s hs
    apply hf
    unfold ordered at hs
    split_ifs at hs <;> simp at hs <;> exact hs.1
  generalize ordered steps inverse_chain = l at hf' ⊢
  generalize hs : Id.run (forIn l _ _) = s
  have key : (∀ a, s.2 = some a → a.Good) ∧
      (run_in_pipeline s.1 c st >>= fun d => .ok ((match s.2 with | some a => a.apply d.1 | none => d.1), d.2)) =
        l.toList.foldlM (stepStack inverse_chain) (c, st) := by
    rw [← hs]
    refine array_inv l _ _
      (fun i (s : Array (Exec ℝ) × Option (Affine ℝ)) => (∀ a, s.2 = some a → a.Good) ∧
        (run_in_pipeline s.1 c st >>= fun d => .ok ((match s.2 with | some a => a.apply d.1 | none => d.1), d.2)) =
          (l.toList.take i).foldlM (stepStack inverse_chain) (c, st))
      (fun s => (∀ a, s.2 = some a → a.Good) ∧
        (run_in_pipeline s.1 c st >>= fun d => .ok ((match s.2 with | some a => a.apply d.1 | none => d.1), d.2)) =
          l.toList.foldlM (stepStack inverse_chain) (c, st))
      ⟨by simp, rfl⟩ (fun s h => by rwa [List.take_of_length_le (by simp)] at h) ?_
    rintro i hi ⟨out, pending⟩ ⟨a1, a2⟩
    simp only at a1 a2
    right
    have hF := hf' l[i] (by simp)
    have ht : (l.toList.take (i + 1)).foldlM (stepStack inverse_chain) (c, st) =
        ((l.toList.take i).foldlM (stepStack inverse_chain) (c, st) >>= fun d => stepStack inverse_chain d l[i]) := by
      rw [List.take_add_one, List.foldlM_append, List.getElem?_eq_getElem (by simpa using hi)]
      simp
    rw [ht, ← a2]
    cases ha : l[i].inner.affine (decide (l[i].inverted ≠ inverse_chain)) with
    | some a =>
      obtain ⟨g, ga⟩ := hF _ a ha
      have hp : ∀ d, stepStack inverse_chain d l[i] = .ok (a.apply d.1, d.2) := by
        intro d
        rw [← ga d.1 d.2]; unfold stepStack
        by_cases h : l[i].inverted = inverse_chain <;> simp [h]
      refine ⟨_, by simp only [ha]; rfl, ?_, ?_⟩
      · intro b hb
        simp only [Option.some.injEq] at hb
        subst hb
        cases pending with
        | none => exact g
        | some p => exact (Affine.then_apply p a (a1 p rfl) g).1
      · simp only [hp]
        cases run_in_pipeline out c st with
        | error e => rfl
        | ok d =>
          cases pending with
          | none => rfl
          | some p =>
            exact congrArg (fun q => Except.ok (q, d.2)) ((Affine.then_apply p a (a1 p rfl) g).2 d.1)
    | none =>
      refine ⟨_, by simp only [ha]; rfl, by simp, ?_⟩
      simp only
      rw [run_in_pipeline_push, flush_run_in_pipeline]
      have hp : ∀ d, stepStack inverse_chain d l[i] = (if decide (l[i].inverted ≠ inverse_chain) = true then
          Exec.Inverse l[i].inner else Exec.Forward l[i].inner).pointStack d := by
        intro d; unfold stepStack
        by_cases h : l[i].inverted = inverse_chain <;> simp [h, Exec.pointStack]
      simp only [hp]
      have bind_ok (x : Except TransformError (Coord ℝ × PipelineStack ℝ)) : (x >>= fun d => .ok d) = x := by
        cases x <;> rfl
      exact bind_ok _
  simp only [id_run, id_pure]
  rw [flush_run_in_pipeline, key.2]

/-- What `build_pipeline` stores in the two plan fields (stated, not derived). -/
structure Planned (p : Pipeline ℝ) : Prop where
  forward : p.forward_plan = plan p.steps false
  inverse : p.inverse_plan = plan p.steps true

/-- Without a stack, the pipeline forward is the steps one after the other, skipping `+omit_fwd`, and its inverse
is the steps in reverse order, each the other way, skipping `+omit_inv`. -/
theorem pipeline_composite (p : Pipeline ℝ) (hp : Planned p) (hu : p.uses_stack = false)
    (hf : ∀ s ∈ p.steps, Faithful s.inner) (c : Coord ℝ) :
    p.forward c = (ordered p.steps false).toList.foldlM (stepPoint false) c ∧
    p.inverse c = (ordered p.steps true).toList.foldlM (stepPoint true) c := by
  constructor
  · rw [← plan_correct p.steps false hf c, ← hp.forward]
    unfold Pipeline.forward
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  · rw [← plan_correct p.steps true hf c, ← hp.inverse]
    unfold Pipeline.inverse
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]

/-- With a stack, the same from the stack the pipeline holds. -/
theorem pipeline_composite_stack (p : Pipeline ℝ) (hp : Planned p) (hu : p.uses_stack = true)
    (hf : ∀ s ∈ p.steps, FaithfulStack s.inner) (c : Coord ℝ) :
    p.forward c = Except.map Prod.fst ((ordered p.steps false).toList.foldlM (stepStack false) (c, p.stack)) ∧
    p.inverse c = Except.map Prod.fst ((ordered p.steps true).toList.foldlM (stepStack true) (c, p.stack)) := by
  have hl : p.lock_stack = p.stack := rfl
  constructor
  · rw [← plan_correct_stack p.steps false hf c, ← hp.forward]
    unfold Pipeline.forward
    simp only [hu, not_true_eq_false, if_false, hl]
    cases run_in_pipeline p.forward_plan c p.stack <;> rfl
  · rw [← plan_correct_stack p.steps true hf c, ← hp.inverse]
    unfold Pipeline.inverse
    simp only [hu, not_true_eq_false, if_false, hl]
    cases run_in_pipeline p.inverse_plan c p.stack <;> rfl

end ProjModel.Gen.engine.plan

/-! ## `push` / step / `pop` -/

namespace ProjModel.Gen.engine.plan

open LotC
open ProjModel.Gen.projections.conversions

/-- The components of `c` where `push`/`pop` select, those of `d` elsewhere. -/
def guarded (a0 a1 a2 a3 : Bool) (c d : Coord ℝ) : Coord ℝ :=
  ⟨if a0 then c.x else d.x, if a1 then c.y else d.y, if a2 then c.z else d.z, if a3 then c.t else d.t⟩

private theorem sandwich (a0 a1 a2 a3 : Bool) (s0 s1 s2 s3 : Array ℝ) (c d : Coord ℝ)
    (f : Coord ℝ → PipelineStack ℝ → Except TransformError (Coord ℝ × PipelineStack ℝ))
    (hf : ∀ st, f c st = .ok (d, st)) :
    ((PushPop.mk #[a0, a1, a2, a3] .Push).forward_in_pipeline c ⟨#[s0, s1, s2, s3]⟩ >>= fun q =>
      f q.1 q.2 >>= fun r => (PushPop.mk #[a0, a1, a2, a3] .Pop).forward_in_pipeline r.1 r.2) =
    .ok (guarded a0 a1 a2 a3 c d, ⟨#[s0, s1, s2, s3]⟩) := by
  obtain ⟨st, h1, h2⟩ := push_then_pop ℝ a0 a1 a2 a3 c d s0 s1 s2 s3
  rw [h1]
  show (f c st >>= fun r => (PushPop.mk #[a0, a1, a2, a3] .Pop).forward_in_pipeline r.1 r.2) = _
  rw [hf]
  exact h2

/-- The pipeline `+step +proj=push ... +step S +step +proj=pop ...` with the same components: forward is `S` with the
selected components put back, and if `S` run backward from there recovers the other components of the point, the
pipeline inverse gives the point back. Selected components of what `S⁻¹` answers are free. -/
theorem push_step_pop (p : Pipeline ℝ) (hfp : p.forward_plan = plan p.steps false)
    (hip : p.inverse_plan = plan p.steps true) (hu : p.uses_stack = true)
    (a0 a1 a2 a3 : Bool) (s0 s1 s2 s3 : Array ℝ) (hst : p.stack = ⟨#[s0, s1, s2, s3]⟩)
    (n1 n2 n3 : String) (S : Step ℝ)
    (hS : p.steps = #[⟨n1, false, false, false, (PushPop.mk #[a0, a1, a2, a3] .Push).toStep⟩,
      ⟨n2, false, false, false, S⟩, ⟨n3, false, false, false, (PushPop.mk #[a0, a1, a2, a3] .Pop).toStep⟩])
    (haff : FaithfulStack S)
    (hfw : ∀ c st, S.forward_in_pipeline c st = (S.forward c).map (·, st))
    (hbw : ∀ c st, S.inverse_in_pipeline c st = (S.inverse c).map (·, st))
    (c d g : Coord ℝ) (hd : S.forward c = .ok d) (hg : S.inverse (guarded a0 a1 a2 a3 c d) = .ok g)
    (hback : guarded a0 a1 a2 a3 c g = c) :
    p.forward c = .ok (guarded a0 a1 a2 a3 c d) ∧ p.inverse (guarded a0 a1 a2 a3 c d) = .ok c := by
  have hfs : ∀ s ∈ p.steps, FaithfulStack s.inner := by
    intro s hs
    have nil (r : Role) : FaithfulStack ((PushPop.mk #[a0, a1, a2, a3] r).toStep (α := ℝ)) := by
      intro inv a h
      exact absurd (show (none : Option (Affine ℝ)) = some a from h) (by simp)
    rw [hS] at hs
    simp at hs
    rcases hs with rfl | rfl | rfl
    · exact nil _
    · exact haff
    · exact nil _
  have o0 : (ordered p.steps false).toList = p.steps.toList := by rw [hS]; simp [ordered]
  have o1 : (ordered p.steps true).toList = p.steps.toList.reverse := by rw [hS]; simp [ordered]
  have hl : p.lock_stack = p.stack := rfl
  have key (q : Coord ℝ) (b : Bool) (plan' : Array (Exec ℝ)) (h : plan' = plan p.steps b) :
      run_in_pipeline plan' q p.stack = (ordered p.steps b).toList.foldlM (stepStack b) (q, p.stack) := by
    rw [h, plan_correct_stack p.steps b hfs]
  constructor
  · have : p.forward c = Except.map Prod.fst (run_in_pipeline p.forward_plan c p.stack) := by
      unfold Pipeline.forward
      simp only [hu, not_true_eq_false, if_false, hl]
      cases run_in_pipeline p.forward_plan c p.stack <;> rfl
    rw [this, key c false _ hfp, o0, hS, hst]
    have := sandwich a0 a1 a2 a3 s0 s1 s2 s3 c d S.forward_in_pipeline
      (fun st => by rw [hfw, hd]; rfl)
    have e : (#[(⟨n1, false, false, false, (PushPop.mk #[a0, a1, a2, a3] .Push).toStep⟩ : PipeStep ℝ),
          ⟨n2, false, false, false, S⟩,
          ⟨n3, false, false, false, (PushPop.mk #[a0, a1, a2, a3] .Pop).toStep⟩]).toList.foldlM (stepStack false)
          (c, ⟨#[s0, s1, s2, s3]⟩) =
        ((PushPop.mk #[a0, a1, a2, a3] .Push).forward_in_pipeline c ⟨#[s0, s1, s2, s3]⟩ >>= fun q =>
          S.forward_in_pipeline q.1 q.2 >>= fun r =>
            (PushPop.mk #[a0, a1, a2, a3] .Pop).forward_in_pipeline r.1 r.2) := by
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
      rfl
    rw [e, this]
    rfl
  · have : p.inverse (guarded a0 a1 a2 a3 c d) =
        Except.map Prod.fst (run_in_pipeline p.inverse_plan (guarded a0 a1 a2 a3 c d) p.stack) := by
      unfold Pipeline.inverse
      simp only [hu, not_true_eq_false, if_false, hl]
      cases run_in_pipeline p.inverse_plan (guarded a0 a1 a2 a3 c d) p.stack <;> rfl
    rw [this, key _ true _ hip, o1, hS, hst]
    have := sandwich a0 a1 a2 a3 s0 s1 s2 s3 (guarded a0 a1 a2 a3 c d) g S.inverse_in_pipeline
      (fun st => by rw [hbw, hg]; rfl)
    have e : (#[(⟨n1, false, false, false, (PushPop.mk #[a0, a1, a2, a3] .Push).toStep⟩ : PipeStep ℝ),
          ⟨n2, false, false, false, S⟩,
          ⟨n3, false, false, false, (PushPop.mk #[a0, a1, a2, a3] .Pop).toStep⟩]).toList.reverse.foldlM (stepStack true)
          (guarded a0 a1 a2 a3 c d, ⟨#[s0, s1, s2, s3]⟩) =
        ((PushPop.mk #[a0, a1, a2, a3] .Push).forward_in_pipeline (guarded a0 a1 a2 a3 c d) ⟨#[s0, s1, s2, s3]⟩ >>=
          fun q => S.inverse_in_pipeline q.1 q.2 >>= fun r =>
            (PushPop.mk #[a0, a1, a2, a3] .Pop).forward_in_pipeline r.1 r.2) := by
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldlM_cons,
        List.foldlM_nil, bind_pure]
      rfl
    rw [e, this]
    have : guarded a0 a1 a2 a3 (guarded a0 a1 a2 a3 c d) g = c := by
      rw [← hback]
      cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> simp [guarded]
    rw [this]
    rfl

/-- The common `push +v_3`, `unitconvert`, `pop +v_3`: horizontal coordinates and time are converted, the height
comes out as it went in, whatever the step does to it (no `+lon_wrap`), and the pipeline inverse gives the point back. -/
theorem push_unitconvert_pop (p : Pipeline ℝ) (hfp : p.forward_plan = plan p.steps false)
    (hip : p.inverse_plan = plan p.steps true) (hu : p.uses_stack = true)
    (s0 s1 s2 s3 : Array ℝ) (hst : p.stack = ⟨#[s0, s1, s2, s3]⟩) (n1 n2 n3 : String) (u : UnitConvert ℝ)
    (hS : p.steps = #[⟨n1, false, false, false, (PushPop.mk #[false, false, true, false] .Push).toStep⟩,
      ⟨n2, false, false, false, u.toStep⟩, ⟨n3, false, false, false, (PushPop.mk #[false, false, true, false] .Pop).toStep⟩])
    (hk : u.xy_factor ≠ 0) (ti : u.t_in = none) (tu : u.t_out = none) (hl : u.left ≠ .Radians)
    (hw : u.lon_wrap = none) (c : Coord ℝ) :
    p.forward c = .ok ⟨c.x * u.xy_factor, c.y * u.xy_factor, c.z, c.t⟩ ∧
    p.inverse ⟨c.x * u.xy_factor, c.y * u.xy_factor, c.z, c.t⟩ = .ok c := by
  obtain ⟨z', hd⟩ : ∃ z', u.forward c = .ok ⟨c.x * u.xy_factor, c.y * u.xy_factor, z', c.t⟩ := by
    unfold UnitConvert.forward UnitConvert.convert convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, hw, wrap_longitude, num_mul, num_add, id_run, id_pure, pure, Except.pure]
    split_ifs <;> exact ⟨_, rfl⟩
  have hb (q : Coord ℝ) : u.inverse q = .ok ⟨q.x * (1 / u.xy_factor), q.y * (1 / u.xy_factor), q.z * (1 / u.z_factor), q.t⟩ := by
    unfold UnitConvert.inverse UnitConvert.convert convert_time_inverse convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, hl, num_mul, num_div, num_ofScientific, id_run, id_pure, pure, Except.pure, if_false]
    norm_num
  have e1 (x : ℝ) : x * u.xy_factor * (1 / u.xy_factor) = x := by field_simp
  have faith : FaithfulStack u.toStep := by
    intro inv a h
    obtain ⟨good, eq⟩ := UnitConvert.affine_faithful u inv a h
    refine ⟨good, fun q st => ?_⟩
    cases inv
    · have : u.toStep.forward q = .ok (a.apply q) := by simpa using eq q
      show (u.toStep.forward q >>= fun t => pure (t, st)) = _
      rw [this]; rfl
    · have : u.toStep.inverse q = .ok (a.apply q) := by simpa using eq q
      show (u.toStep.inverse q >>= fun t => pure (t, st)) = _
      rw [this]; rfl
  have := push_step_pop p hfp hip hu false false true false s0 s1 s2 s3 hst n1 n2 n3 u.toStep hS faith
    (fun q st => by
      show (u.toStep.forward q >>= fun t => pure (t, st)) = _
      cases u.toStep.forward q <;> rfl)
    (fun q st => by
      show (u.toStep.inverse q >>= fun t => pure (t, st)) = _
      cases u.toStep.inverse q <;> rfl)
    c _ _ hd (hb _) (by simp [guarded, hk])
  simpa [guarded] using this

end ProjModel.Gen.engine.plan
