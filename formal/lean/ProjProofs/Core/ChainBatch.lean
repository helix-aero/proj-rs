import ProjProofs.LemmasC
import ProjProofs.Core.Plan
import ProjModel.Gen.engine.s03
import ProjModel.Gen.projections.conversions.s02
import ProjModel.Gen.projections.axisswap.s02
import ProjProofs.Core.UnitsRunBatch

/-! # A batch is its points one by one, and a failed point stays as it is -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.engine.plan

open LotC

/-- What one point of a batch becomes: a failed one is left alone, the others are transformed or keep their
input and take the error. -/
def pointBatch (g : Coord ℝ → Except TransformError (Coord ℝ)) (q : Coord ℝ × Option TransformError) :
    Coord ℝ × Option TransformError :=
  match q.2 with
  | some e => (q.1, some e)
  | none => match g q.1 with
    | .ok o => (o, none)
    | .error e => (q.1, some e)

/-- `B`, on two slices of the same length, does `g` at every point and nothing else. -/
def Pointwise (g : Coord ℝ → Except TransformError (Coord ℝ))
    (B : Array (Coord ℝ) → Array (Option TransformError) → Array (Coord ℝ) × Array (Option TransformError)) : Prop :=
  ∀ c f, f.size = c.size → (B c f).1.size = c.size ∧ (B c f).2.size = c.size ∧
    ∀ k : ℕ, k < c.size → (Rs.idx (B c f).1 k, Rs.idx (B c f).2 k) = pointBatch g (Rs.idx c k, Rs.idx f k)

private theorem idx_set {β : Type} [Inhabited β] (a : Array β) (i k : ℕ) (v : β) (hk : k < a.size) :
    Rs.idx (Rs.setIdx a i v) k = if i = k then v else Rs.idx a k := by
  simp only [Rs.idx, Rs.setIdx, Int.toNat_natCast, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : i = k
  · subst e; simp [hk]
  · simp [e]

private theorem size_set {β : Type} (a : Array β) (i : ℤ) (v : β) : (Rs.setIdx a i v).size = a.size := by
  simp [Rs.setIdx]

/-- The loop every default batch method runs. -/
private theorem loop_pointwise (g : Coord ℝ → Except TransformError (Coord ℝ)) (c : Array (Coord ℝ))
    (f : Array (Option TransformError)) (h : f.size = c.size)
    (body : ℤ → Array (Coord ℝ) × Array (Option TransformError) →
      Id (ForInStep (Array (Coord ℝ) × Array (Option TransformError))))
    (hb : ∀ (i : ℕ) (s : Array (Coord ℝ) × Array (Option TransformError)), i < s.1.size → s.1.size = s.2.size →
      ∃ s', body i s = .yield s' ∧ s'.1.size = s.1.size ∧ s'.2.size = s.2.size ∧
        ∀ k : ℕ, k < s.1.size → (Rs.idx s'.1 k, Rs.idx s'.2 k) =
          if i = k then pointBatch g (Rs.idx s.1 k, Rs.idx s.2 k) else (Rs.idx s.1 k, Rs.idx s.2 k)) :
    (fun r : Array (Coord ℝ) × Array (Option TransformError) => r.1.size = c.size ∧ r.2.size = c.size ∧
      ∀ k : ℕ, k < c.size → (Rs.idx r.1 k, Rs.idx r.2 k) = pointBatch g (Rs.idx c k, Rs.idx f k))
    (Id.run (forIn (Rs.rangeI 0 (Rs.imin (Int.ofNat c.size) (Int.ofNat f.size))) (c, f) body)) := by
  have hm : Rs.imin (Int.ofNat c.size) (Int.ofNat f.size) = (c.size : ℤ) := by simp [h, Rs.imin]
  rw [hm]
  refine range_inv 0 c.size (by positivity) _ _
    (fun i (s : Array (Coord ℝ) × Array (Option TransformError)) => s.1.size = c.size ∧ s.2.size = c.size ∧
      ∀ k : ℕ, k < c.size → (Rs.idx s.1 k, Rs.idx s.2 k) =
        if (k : ℤ) < i then pointBatch g (Rs.idx c k, Rs.idx f k) else (Rs.idx c k, Rs.idx f k))
    (fun r => r.1.size = c.size ∧ r.2.size = c.size ∧
      ∀ k : ℕ, k < c.size → (Rs.idx r.1 k, Rs.idx r.2 k) = pointBatch g (Rs.idx c k, Rs.idx f k)) ?_ ?_ ?_
  · refine ⟨rfl, h, fun k hk => ?_⟩
    rw [if_neg (by omega)]
  · rintro s ⟨a1, a2, a3⟩
    refine ⟨a1, a2, fun k hk => ?_⟩
    rw [a3 k hk, if_pos (by omega)]
  · rintro i s hi0 hi1 ⟨a1, a2, a3⟩
    right
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hn : n < s.1.size := by omega
    obtain ⟨s', e, b1, b2, b3⟩ := hb n s hn (by omega)
    refine ⟨s', e, b1.trans a1, b2.trans a2, fun k hk => ?_⟩
    rw [b3 k (by omega)]
    by_cases ek : n = k
    · subst ek
      rw [if_pos rfl, a3 n hk, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg ek, a3 k hk]
      by_cases hk' : (k : ℤ) < (n : ℤ)
      · rw [if_pos hk', if_pos (by omega)]
      · rw [if_neg hk', if_neg (by omega)]

/-- The default `Step::forward_batch` (every step without a vector path) is the step point by point. -/
private theorem forward_batch_pointwise (s : Step ℝ) : Pointwise s.forward s.forward_batch' := by
  intro c f h
  unfold Gen.engine.Step.forward_batch'
  simp only [id_bind]
  refine loop_pointwise s.forward c f h _ ?_
  rintro i ⟨u, v⟩ hi hs
  simp only at hi hs ⊢
  have hiv : i < v.size := by omega
  by_cases hn : (Rs.idx v i).isNone = true
  · have hn' : Rs.idx v i = none := by simpa using hn
    cases hg : s.forward (Rs.idx u i) with
    | ok o =>
      refine ⟨(Rs.setIdx u i o, v), by simp only [hn, if_true]; rfl, size_set _ _ _, rfl, fun k hk => ?_⟩
      simp only [idx_set u i k o hk]
      by_cases e : i = k
      · subst e; simp [pointBatch, hn', hg]
      · simp [e]
    | error err =>
      refine ⟨(u, Rs.setIdx v i (some err)), by simp only [hn, if_true]; rfl, rfl, size_set _ _ _, fun k hk => ?_⟩
      simp only [idx_set v i k (some err) (by omega)]
      by_cases e : i = k
      · subst e; simp [pointBatch, hn', hg]
      · simp [e]
  · refine ⟨(u, v), by simp only [hn, if_false]; rfl, rfl, rfl, fun k hk => ?_⟩
    by_cases e : i = k
    · subst e
      cases hv : Rs.idx v i with
      | none => simp [hv] at hn
      | some err => simp [pointBatch, hv]
    · simp [e]

private theorem inverse_batch_pointwise (s : Step ℝ) : Pointwise s.inverse s.inverse_batch' := by
  intro c f h
  unfold Gen.engine.Step.inverse_batch'
  simp only [id_bind]
  refine loop_pointwise s.inverse c f h _ ?_
  rintro i ⟨u, v⟩ hi hs
  simp only at hi hs ⊢
  have hiv : i < v.size := by omega
  by_cases hn : (Rs.idx v i).isNone = true
  · have hn' : Rs.idx v i = none := by simpa using hn
    cases hg : s.inverse (Rs.idx u i) with
    | ok o =>
      refine ⟨(Rs.setIdx u i o, v), by simp only [hn, if_true]; rfl, size_set _ _ _, rfl, fun k hk => ?_⟩
      simp only [idx_set u i k o hk]
      by_cases e : i = k
      · subst e; simp [pointBatch, hn', hg]
      · simp [e]
    | error err =>
      refine ⟨(u, Rs.setIdx v i (some err)), by simp only [hn, if_true]; rfl, rfl, size_set _ _ _, fun k hk => ?_⟩
      simp only [idx_set v i k (some err) (by omega)]
      by_cases e : i = k
      · subst e; simp [pointBatch, hn', hg]
      · simp [e]
  · refine ⟨(u, v), by simp only [hn, if_false]; rfl, rfl, rfl, fun k hk => ?_⟩
    by_cases e : i = k
    · subst e
      cases hv : Rs.idx v i with
      | none => simp [hv] at hn
      | some err => simp [pointBatch, hv]
    · simp [e]

/-- A plan entry whose batch method is its point method, and which is not a `push`/`pop` for the batch. -/
def Exec.Batches : Exec ℝ → Prop
  | .Forward s => s.stack_op false = none ∧ Pointwise s.forward s.forward_batch
  | .Inverse s => s.stack_op true = none ∧ Pointwise s.inverse s.inverse_batch
  | .Affine _ => True

private theorem fold_failed (l : List (Exec ℝ)) (c : Coord ℝ) (e : TransformError) :
    l.foldl (fun q x => pointBatch x.point q) (c, some e) = (c, some e) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

private theorem fold_live (l : List (Exec ℝ)) (c : Coord ℝ) :
    match l.foldlM (fun c e => e.point c) c with
    | .ok o => l.foldl (fun q x => pointBatch x.point q) (c, none) = (o, none)
    | .error e => (l.foldl (fun q x => pointBatch x.point q) (c, none)).2 = some e := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldl_cons]
    cases h : x.point c with
    | ok d =>
      have : pointBatch x.point (c, none) = (d, none) := by simp [pointBatch, h]
      rw [this]
      exact ih d
    | error e =>
      have : pointBatch x.point (c, none) = (c, some e) := by simp [pointBatch, h]
      rw [this, fold_failed]
      rfl

private theorem run_batch_fold (p : Array (Exec ℝ)) (hp : ∀ e ∈ p.toList, e.Batches) (c : Array (Coord ℝ))
    (f : Array (Option TransformError)) (h : f.size = c.size) :
    (run_batch p c f).1.size = c.size ∧ (run_batch p c f).2.size = c.size ∧ ∀ k : ℕ, k < c.size →
      (Rs.idx (run_batch p c f).1 k, Rs.idx (run_batch p c f).2 k) =
        p.toList.foldl (fun q x => pointBatch x.point q) (Rs.idx c k, Rs.idx f k) := by
  unfold run_batch
  simp only [id_bind, ← Array.forIn_toList (xs := p)]
  generalize ({ axes := Array.replicate 4 default } : BatchStack ℝ) = st
  generalize p.toList = l at hp ⊢
  induction l generalizing c f st with
  | nil => exact ⟨rfl, h, fun k hk => rfl⟩
  | cons x l ih =>
    have hx := hp x (by simp)
    have hl : ∀ e ∈ l, e.Batches := fun e he => hp e (by simp [he])
    have next : ∀ (c' : Array (Coord ℝ)) (f' : Array (Option TransformError)), c'.size = c.size → f'.size = c.size →
        (∀ k : ℕ, k < c.size → (Rs.idx c' k, Rs.idx f' k) = pointBatch x.point (Rs.idx c k, Rs.idx f k)) →
        ∀ R : Array (Coord ℝ) × Array (Option TransformError),
          (R.1.size = c'.size ∧ R.2.size = c'.size ∧ ∀ k : ℕ, k < c'.size → (Rs.idx R.1 k, Rs.idx R.2 k) =
            l.foldl (fun q x => pointBatch x.point q) (Rs.idx c' k, Rs.idx f' k)) →
          R.1.size = c.size ∧ R.2.size = c.size ∧ ∀ k : ℕ, k < c.size → (Rs.idx R.1 k, Rs.idx R.2 k) =
            (x :: l).foldl (fun q x => pointBatch x.point q) (Rs.idx c k, Rs.idx f k) := by
      intro c' f' hc hf' hk R ⟨r1, r2, r3⟩
      refine ⟨r1.trans hc, r2.trans hc, fun k k' => ?_⟩
      rw [r3 k (by omega), List.foldl_cons, hk k k']
    rw [List.forIn_cons]
    cases x with
    | Forward s =>
      obtain ⟨so, pw⟩ := hx
      obtain ⟨w1, w2, w3⟩ := pw c f h
      simp only [Option.bind_some, so]
      exact next _ _ w1 w2 w3 _ (ih _ _ (w2.trans w1.symm) st hl)
    | Inverse s =>
      obtain ⟨so, pw⟩ := hx
      obtain ⟨w1, w2, w3⟩ := pw c f h
      simp only [Option.bind_some, so]
      exact next _ _ w1 w2 w3 _ (ih _ _ (w2.trans w1.symm) st hl)
    | Affine a =>
      obtain ⟨a1, a2, a3⟩ := run_batch_affine a c f h
      have w3 : ∀ k : ℕ, k < c.size → (Rs.idx (run_batch #[.Affine a] c f).1 k, Rs.idx f k) =
          pointBatch (Exec.Affine a).point (Rs.idx c k, Rs.idx f k) := by
        intro k hk
        rw [a3 k hk]
        cases hv : Rs.idx f k <;> simp [pointBatch, Exec.point, hv]
      simp only [Option.bind_none]
      exact next _ _ a2 h w3 _ (ih _ _ (h.trans a2.symm) st hl)

/-- A whole plan over a slice: a point that had failed is left alone; a live one gets exactly what `run` gives it,
value or error. On an error the slot keeps the input of the entry that refused, not of the whole plan. -/
theorem run_batch_pointwise (p : Array (Exec ℝ)) (hp : ∀ e ∈ p.toList, e.Batches) (c : Array (Coord ℝ))
    (f : Array (Option TransformError)) (h : f.size = c.size) (k : ℕ) (hk : k < c.size) :
    (∀ e, Rs.idx f k = some e →
      Rs.idx (run_batch p c f).1 k = Rs.idx c k ∧ Rs.idx (run_batch p c f).2 k = some e) ∧
    (Rs.idx f k = none → match run p (Rs.idx c k) with
      | .ok o => Rs.idx (run_batch p c f).1 k = o ∧ Rs.idx (run_batch p c f).2 k = none
      | .error e => Rs.idx (run_batch p c f).2 k = some e) := by
  have key := (run_batch_fold p hp c f h).2.2 k hk
  constructor
  · intro e he
    rw [he, fold_failed] at key
    exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩
  · intro he
    rw [he] at key
    have live := fold_live p.toList (Rs.idx c k)
    rw [run_eq]
    cases hr : p.toList.foldlM (fun c e => e.point c) (Rs.idx c k) with
    | ok o =>
      rw [hr] at live
      simp only at live
      rw [live] at key
      exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩
    | error e =>
      rw [hr] at live
      simp only at live ⊢
      rw [← live]
      exact congrArg Prod.snd key

/-- `Pipeline::forward_batch` without a stack is `Pipeline::forward` on each point. -/
theorem pipeline_forward_batch (p : Pipeline ℝ) (hu : p.uses_stack = false)
    (hp : ∀ e ∈ p.forward_plan.toList, e.Batches) (c : Array (Coord ℝ)) (f : Array (Option TransformError))
    (h : f.size = c.size) (k : ℕ) (hk : k < c.size) :
    (∀ e, Rs.idx f k = some e →
      Rs.idx (p.forward_batch c f).1 k = Rs.idx c k ∧ Rs.idx (p.forward_batch c f).2 k = some e) ∧
    (Rs.idx f k = none → match p.forward (Rs.idx c k) with
      | .ok o => Rs.idx (p.forward_batch c f).1 k = o ∧ Rs.idx (p.forward_batch c f).2 k = none
      | .error e => Rs.idx (p.forward_batch c f).2 k = some e) := by
  have eb : p.forward_batch c f = run_batch p.forward_plan c f := by
    unfold Pipeline.forward_batch
    simp only [hu, Bool.false_eq_true, false_and, if_false]
    rfl
  have es : p.forward (Rs.idx c k) = run p.forward_plan (Rs.idx c k) := by
    unfold Pipeline.forward
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  rw [eb, es]
  exact run_batch_pointwise p.forward_plan hp c f h k hk

/-- A step without a vector path and without a stack role: `unitconvert`, `axisswap` and most others. -/
structure PlainBatch (s : Step ℝ) : Prop where
  forward : s.forward_batch = s.forward_batch'
  inverse : s.inverse_batch = s.inverse_batch'
  stack : ∀ b, s.stack_op b = none

private theorem flush_batches (out : Array (Exec ℝ)) (pending : Option (Affine ℝ)) (h : ∀ e ∈ out.toList, e.Batches) :
    ∀ e ∈ (flush out pending).toList, e.Batches := by
  intro e he
  unfold flush at he
  cases pending with
  | none => exact h e he
  | some a =>
    simp only [Option.filter] at he
    by_cases c : a.beq Affine.IDENTITY = false
    · simp only [c, decide_true, if_true, id_run, id_pure, id_bind, Array.toList_push, List.mem_append,
        List.mem_singleton] at he
      rcases he with he | rfl
      · exact h e he
      · exact trivial
    · simp only [c, decide_false, Bool.false_eq_true, if_false] at he
      exact h e he

theorem plan_batches (steps : Array (PipeStep ℝ)) (b : Bool) (hs : ∀ s ∈ steps, PlainBatch s.inner) :
    ∀ e ∈ (plan steps b).toList, e.Batches := by
  unfold plan
  simp only [id_bind]
  rw [show (if b = true then steps.reverse.filter fun s => !s.omit_inv else steps.filter fun s => !s.omit_fwd) =
    ordered steps b from rfl]
  have hs' : ∀ s ∈ (ordered steps b).toList, PlainBatch s.inner := by
    intro s h
    apply hs
    unfold ordered at h
    split_ifs at h <;> simp at h <;> exact h.1
  generalize ordered steps b = l at hs' ⊢
  generalize hr : Id.run (forIn l _ _) = r
  have key : ∀ e ∈ r.1.toList, e.Batches := by
    rw [← hr]
    refine array_inv l _ _
      (fun _ (s : Array (Exec ℝ) × Option (Affine ℝ)) => ∀ e ∈ s.1.toList, e.Batches)
      (fun s => ∀ e ∈ s.1.toList, e.Batches) (by simp) (fun s h => h) ?_
    rintro i hi ⟨out, pending⟩ h
    right
    have hS := hs' l[i] (by simp)
    cases ha : l[i].inner.affine (decide (l[i].inverted ≠ b)) with
    | some a => exact ⟨(out, some ((Option.map (fun earlier => earlier.then' a) pending).getD a)), by simp only [ha]; rfl, h⟩
    | none =>
      refine ⟨_, by simp only [ha]; rfl, fun e he => ?_⟩
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact flush_batches out pending h e he
      · split_ifs
        · exact ⟨hS.stack _, hS.inverse ▸ inverse_batch_pointwise _⟩
        · exact ⟨hS.stack _, hS.forward ▸ forward_batch_pointwise _⟩
  simp only [id_run, id_pure]
  exact flush_batches _ _ key

/-- A pipeline of steps without a vector path or a stack: its batch forward is its forward point by point, whatever
the plan merged; points that had failed are left as they were. -/
theorem pipeline_forward_batch_plain (p : Pipeline ℝ) (hf : p.forward_plan = plan p.steps false)
    (hu : p.uses_stack = false) (hs : ∀ s ∈ p.steps, PlainBatch s.inner) (c : Array (Coord ℝ))
    (f : Array (Option TransformError)) (h : f.size = c.size) (k : ℕ) (hk : k < c.size) :
    (∀ e, Rs.idx f k = some e →
      Rs.idx (p.forward_batch c f).1 k = Rs.idx c k ∧ Rs.idx (p.forward_batch c f).2 k = some e) ∧
    (Rs.idx f k = none → match p.forward (Rs.idx c k) with
      | .ok o => Rs.idx (p.forward_batch c f).1 k = o ∧ Rs.idx (p.forward_batch c f).2 k = none
      | .error e => Rs.idx (p.forward_batch c f).2 k = some e) :=
  pipeline_forward_batch p hu (hf ▸ plan_batches p.steps false hs) c f h k hk

/-- `unitconvert` and `axisswap` are such steps. -/
theorem units_axes_plainBatch (u : Gen.projections.conversions.UnitConvert ℝ)
    (a : Gen.projections.axisswap.AxisSwap ℝ) : PlainBatch u.toStep ∧ PlainBatch a.toStep :=
  ⟨⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩⟩

end ProjModel.Gen.engine.plan
