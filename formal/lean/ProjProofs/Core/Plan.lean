import ProjProofs.LemmasC
import ProjModel.Gen.engine.plan.s02

/-! # `plan`: the merge of the affine steps of a pipeline -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.plan

open LotC

/-- The components of a point as an array. -/
def comps {α : Type} (c : Coord α) : Array α := #[c.x, c.y, c.z, c.t]

theorem coord_ext {α : Type} [Inhabited α] (c d : Coord α) (h : ∀ j, 0 ≤ j → j < 4 → Rs.idx (comps c) j = Rs.idx (comps d) j) :
    c = d := by
  obtain ⟨x, y, z, t⟩ := c
  obtain ⟨x', y', z', t'⟩ := d
  have h0 := h 0 (by norm_num) (by norm_num)
  have h1 := h 1 (by norm_num) (by norm_num)
  have h2 := h 2 (by norm_num) (by norm_num)
  have h3 := h 3 (by norm_num) (by norm_num)
  simp [comps] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

theorem comps_mk {α : Type} [Inhabited α] (a : Array α) :
    ∀ j, 0 ≤ j → j < 4 → Rs.idx (comps ⟨Rs.idx a 0, Rs.idx a 1, Rs.idx a 2, Rs.idx a 3⟩) j = Rs.idx a j := by
  intro j h0 h1
  interval_cases j <;> simp [comps]

/-- What every affine step of the crate is: made by `new`, from places that exist. -/
structure Affine.Good (a : Affine ℝ) : Prop where
  made : a = Affine.new a.src a.mul
  size : a.src.size = 4
  range : ∀ j, 0 ≤ j → j < 4 → 0 ≤ Rs.idx a.src j ∧ Rs.idx a.src j < 4

/-- The three ways to run an affine step (in place, swapped, general) are one formula. -/
theorem Affine.apply_eq (a : Affine ℝ) (h : a.Good) (c : Coord ℝ) (j : ℤ) (h0 : 0 ≤ j) (h4 : j < 4) :
    Rs.idx (comps (a.apply c)) j = Rs.idx (comps c) (Rs.idx a.src j) * Rs.idx a.mul j := by
  obtain ⟨hm, hs, hr⟩ := h
  have hsh : a.shape = (Affine.new a.src a.mul).shape := by rw [← hm]
  have and3 : ∀ k : ℤ, 0 ≤ k → k < 4 → Rs.bitAnd k 3 = k := by
    intro k h0 h1; interval_cases k <;> rfl
  unfold Affine.new at hsh
  simp only [id_run, id_pure] at hsh
  unfold apply
  split_ifs at hsh with h1 h2
  · simp only [hsh, id_run, id_pure]
    obtain ⟨-, e0, e1, e2, e3⟩ := h1
    interval_cases j <;> simp [comps, e0, e1, e2, e3]
  · simp only [hsh, id_run, id_pure]
    obtain ⟨-, e0, e1, e2, e3⟩ := h2
    interval_cases j <;> simp [comps, e0, e1, e2, e3]
  · simp only [hsh, id_run, id_pure]
    have r0 := hr 0 (by norm_num) (by norm_num)
    have r1 := hr 1 (by norm_num) (by norm_num)
    have r2 := hr 2 (by norm_num) (by norm_num)
    have r3 := hr 3 (by norm_num) (by norm_num)
    rw [and3 _ r0.1 r0.2, and3 _ r1.1 r1.2, and3 _ r2.1 r2.2, and3 _ r3.1 r3.2]
    interval_cases j <;> simp [comps]

theorem Affine.new_good (src : Array ℤ) (mul : Array ℝ) (h : src.size = 4)
    (hr : ∀ j, 0 ≤ j → j < 4 → 0 ≤ Rs.idx src j ∧ Rs.idx src j < 4) : (Affine.new src mul).Good :=
  ⟨rfl, h, hr⟩

theorem Affine.scale_good (xy z : ℝ) : (Affine.scale xy z).Good := by
  refine Affine.new_good _ _ rfl ?_
  intro j h0 h1
  interval_cases j <;> simp

theorem Affine.then_eq (a b : Affine ℝ) : (a.then' b).src.size = 4 ∧
    ∀ j, 0 ≤ j → j < 4 → Rs.idx (a.then' b).src j = Rs.idx a.src (Rs.idx b.src j) ∧
      Rs.idx (a.then' b).mul j = Rs.idx a.mul (Rs.idx b.src j) * Rs.idx b.mul j := by
  unfold then'
  simp only [id_bind]
  generalize hs : Id.run (forIn (Rs.rangeI 0 4) _ _) = s
  have key : s.1.size = 4 ∧ s.2.size = 4 ∧ ∀ j, 0 ≤ j → j < 4 → Rs.idx s.1 j = Rs.idx a.src (Rs.idx b.src j) ∧
      Rs.idx s.2 j = Rs.idx a.mul (Rs.idx b.src j) * Rs.idx b.mul j := by
    rw [← hs]
    refine range_inv 0 4 (by norm_num) _ _
      (fun i (s : Array ℤ × Array ℝ) => s.1.size = 4 ∧ s.2.size = 4 ∧ ∀ j, 0 ≤ j → j < i → Rs.idx s.1 j = Rs.idx a.src (Rs.idx b.src j) ∧
        Rs.idx s.2 j = Rs.idx a.mul (Rs.idx b.src j) * Rs.idx b.mul j) _ ?_ (fun s h => h) ?_
    · exact ⟨by simp, by simp, fun j h0 h1 => by omega⟩
    · rintro i ⟨u, v⟩ hi0 hi1 ⟨a1, a2, a3⟩
      right
      refine ⟨_, rfl, by simpa using a1, by simpa using a2, ?_⟩
      intro j hj0 hj1
      simp only at a1 a2 a3 ⊢
      rw [idx_setIdx _ _ _ _ hi0 hj0 (by omega), idx_setIdx _ _ _ _ hi0 hj0 (by omega)]
      by_cases e : i = j
      · subst e; simp
      · rw [if_neg e, if_neg e]; exact a3 j hj0 (by omega)
  exact ⟨key.1, key.2.2⟩

/-- The heart of the plan: the step `then'` builds gives, at every point, what the two steps give one after
the other. -/
theorem Affine.then_apply (a b : Affine ℝ) (ha : a.Good) (hb : b.Good) :
    (a.then' b).Good ∧ ∀ c, (a.then' b).apply c = b.apply (a.apply c) := by
  obtain ⟨h1, h2⟩ := a.then_eq b
  have hg : (a.then' b).Good := by
    refine ⟨rfl, h1, ?_⟩
    intro j h0 h4
    have := hb.range j h0 h4
    rw [(h2 j h0 h4).1]
    exact ha.range _ this.1 this.2
  refine ⟨hg, fun c => coord_ext _ _ fun j h0 h4 => ?_⟩
  have r := hb.range j h0 h4
  rw [Affine.apply_eq _ hg c j h0 h4, Affine.apply_eq _ hb _ j h0 h4, Affine.apply_eq _ ha c _ r.1 r.2,
    (h2 j h0 h4).1, (h2 j h0 h4).2]
  ring

/-- The step `flush` drops is the one that does nothing. -/
theorem Affine.identity_apply (a : Affine ℝ) (h : a.beq Affine.IDENTITY = true) (c : Coord ℝ) : a.apply c = c := by
  obtain ⟨src, mul, shape⟩ := a
  simp only [Affine.beq, Affine.IDENTITY, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  replace h1 := of_decide_eq_true h1
  replace h4 := of_decide_eq_true h4
  subst h1; subst h4
  obtain ⟨l⟩ := mul
  simp at h2
  match l, h2 with
  | [m0, m1, m2, m3], _ =>
    simp [Array.replicate, List.replicate] at h3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
    simp [apply, one_lit]

/-- One step of a plan. -/
noncomputable def Exec.point : Exec ℝ → Coord ℝ → Except TransformError (Coord ℝ)
  | .Forward s, c => s.forward c
  | .Inverse s, c => s.inverse c
  | .Affine a, c => .ok (a.apply c)

theorem run_eq (p : Array (Exec ℝ)) (c : Coord ℝ) : run p c = p.toList.foldlM (fun c e => e.point c) c := by
  unfold run
  simp only [← Array.forIn_toList]
  induction p.toList generalizing c with
  | nil => rfl
  | cons e l ih =>
    rw [List.forIn_cons, List.foldlM_cons]
    cases e with
    | Forward s =>
      simp only [Exec.point]
      cases s.forward c with
      | error e => rfl
      | ok d => exact ih d
    | Inverse s =>
      simp only [Exec.point]
      cases s.inverse c with
      | error e => rfl
      | ok d => exact ih d
    | Affine a => exact ih _

theorem run_push (p : Array (Exec ℝ)) (e : Exec ℝ) (c : Coord ℝ) : run (p.push e) c = (run p c >>= e.point) := by
  rw [run_eq, run_eq, Array.toList_push, List.foldlM_append]
  congr 1
  funext d
  simp

/-- One step of a pipeline, taken in the direction the chain asks for. -/
def stepPoint (inverse_chain : Bool) (c : Coord ℝ) (s : PipeStep ℝ) : Except TransformError (Coord ℝ) :=
  if s.inverted ≠ inverse_chain then s.inner.inverse c else s.inner.forward c

/-- The steps a chain goes through, in order. -/
def ordered (steps : Array (PipeStep ℝ)) (inverse_chain : Bool) : Array (PipeStep ℝ) :=
  if inverse_chain then steps.reverse.filter fun s => !s.omit_inv else steps.filter fun s => !s.omit_fwd

/-- The contract of `Step::affine`: the affine form is the step itself. `unitconvert` and `axisswap` are the only
steps with one (`UnitConvert.affine_eq`, `AxisSwap.affine_eq`). -/
def Faithful (s : Step ℝ) : Prop :=
  ∀ inv a, s.affine inv = some a → a.Good ∧ ∀ c, (if inv = true then s.inverse c else s.forward c) = .ok (a.apply c)

theorem flush_run (out : Array (Exec ℝ)) (pending : Option (Affine ℝ)) (c : Coord ℝ) :
    run (flush out pending) c = (run out c >>= fun d => .ok (match pending with | some a => a.apply d | none => d)) := by
  have bind_ok (x : Except TransformError (Coord ℝ)) : (x >>= fun d => .ok d) = x := by cases x <;> rfl
  unfold flush
  cases pending with
  | none => simp only [Option.filter]; exact (bind_ok _).symm
  | some a =>
    simp only [Option.filter]
    by_cases h : a.beq Affine.IDENTITY = false
    · simp only [h, decide_true, if_true]
      exact run_push _ _ _
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      have : ∀ d, a.apply d = d := a.identity_apply (by simpa using h)
      simp only [this]
      exact (bind_ok _).symm

/-- A plan is its pipeline: at every point, in both directions, running the merged steps gives the same answer or
the same error as running every step in turn. -/
theorem plan_correct (steps : Array (PipeStep ℝ)) (inverse_chain : Bool) (hf : ∀ s ∈ steps, Faithful s.inner) (c : Coord ℝ) :
    run (plan steps inverse_chain) c = (ordered steps inverse_chain).toList.foldlM (stepPoint inverse_chain) c := by
  unfold plan
  simp only [id_bind]
  rw [show (if inverse_chain = true then steps.reverse.filter fun s => !s.omit_inv else steps.filter fun s => !s.omit_fwd) =
    ordered steps inverse_chain from rfl]
  have hf' : ∀ s ∈ (ordered steps inverse_chain).toList, Faithful s.inner := by
    intro s hs
    apply hf
    unfold ordered at hs
    split_ifs at hs <;> simp at hs <;> exact hs.1
  generalize ordered steps inverse_chain = l at hf' ⊢
  generalize hs : Id.run (forIn l _ _) = s
  have key : (∀ a, s.2 = some a → a.Good) ∧
      (run s.1 c >>= fun d => .ok (match s.2 with | some a => a.apply d | none => d)) = l.toList.foldlM (stepPoint inverse_chain) c := by
    rw [← hs]
    refine array_inv l _ _
      (fun i (s : Array (Exec ℝ) × Option (Affine ℝ)) => (∀ a, s.2 = some a → a.Good) ∧
        (run s.1 c >>= fun d => .ok (match s.2 with | some a => a.apply d | none => d)) = (l.toList.take i).foldlM (stepPoint inverse_chain) c)
      (fun s => (∀ a, s.2 = some a → a.Good) ∧
        (run s.1 c >>= fun d => .ok (match s.2 with | some a => a.apply d | none => d)) = l.toList.foldlM (stepPoint inverse_chain) c)
      ⟨by simp, rfl⟩ (fun s h => by rwa [List.take_of_length_le (by simp)] at h) ?_
    rintro i hi ⟨out, pending⟩ ⟨a1, a2⟩
    simp only at a1 a2
    right
    have hF := hf' l[i] (by simp)
    have ht : (l.toList.take (i + 1)).foldlM (stepPoint inverse_chain) c =
        ((l.toList.take i).foldlM (stepPoint inverse_chain) c >>= fun d => stepPoint inverse_chain d l[i]) := by
      rw [List.take_add_one, List.foldlM_append, List.getElem?_eq_getElem (by simpa using hi)]
      simp
    rw [ht, ← a2]
    cases ha : l[i].inner.affine (decide (l[i].inverted ≠ inverse_chain)) with
    | some a =>
      obtain ⟨g, ga⟩ := hF _ a ha
      have hp : ∀ d, stepPoint inverse_chain d l[i] = .ok (a.apply d) := by
        intro d
        rw [← ga d]; unfold stepPoint
        by_cases h : l[i].inverted = inverse_chain <;> simp [h]
      refine ⟨_, by simp only [ha]; rfl, ?_, ?_⟩
      · intro b hb
        simp only [Option.some.injEq] at hb
        subst hb
        cases pending with
        | none => exact g
        | some p => exact (Affine.then_apply p a (a1 p rfl) g).1
      · simp only [hp]
        cases run out c with
        | error e => rfl
        | ok d =>
          cases pending with
          | none => rfl
          | some p => exact congrArg Except.ok ((Affine.then_apply p a (a1 p rfl) g).2 d)
    | none =>
      refine ⟨_, by simp only [ha]; rfl, by simp, ?_⟩
      simp only
      rw [run_push, flush_run]
      have hp : ∀ d, stepPoint inverse_chain d l[i] = (if decide (l[i].inverted ≠ inverse_chain) = true then Exec.Inverse l[i].inner else Exec.Forward l[i].inner).point d := by
        intro d; unfold stepPoint
        by_cases h : l[i].inverted = inverse_chain <;> simp [h, Exec.point]
      simp only [hp]
      have bind_ok (x : Except TransformError (Coord ℝ)) : (x >>= fun d => .ok d) = x := by cases x <;> rfl
      exact bind_ok _
  simp only [id_run, id_pure]
  rw [flush_run, key.2]

end ProjModel.Gen.engine.plan
