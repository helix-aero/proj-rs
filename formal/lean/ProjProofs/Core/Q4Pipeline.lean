import ProjProofs.LemmasC
import ProjProofs.Core.TxCreate

/-! # What an accepted pipeline is -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Pipeline

open Gen.engine LotC TxCreate

variable {α : Type} [Num α]

/-- The kinds each step of a chain reads and writes, in the direction it is used. -/
def Q4Kind (steps : Array (PipeStep α)) (i : ℕ) : IoKind × IoKind := Rs.idx (step_kinds (α := α) steps) i

/-- What is true of every accepted pipeline. -/
structure Q4Built (p : Pipeline α) : Prop where
  forward : p.forward_plan = plan.plan (α := α) p.steps false
  inverse : p.inverse_plan = plan.plan (α := α) p.steps true
  empty : p.lock_stack = PipelineStack.new (α := α)
  stack : p.uses_stack = p.steps.any fun s => s.inner.needs_pipeline_stack
  size : (step_kinds (α := α) p.steps).size = p.steps.size
  reads : p.input_kind = (Q4Kind p.steps 0).1
  writes : p.output_kind = (Q4Kind p.steps (p.steps.size - 1)).2
  chain : ∀ i, i + 1 < p.steps.size → kinds_compatible (α := α) (Q4Kind p.steps i).2 (Q4Kind p.steps (i + 1)).1 = true
  usable : ∀ s ∈ p.steps, s.omit_fwd = false → s.inverted = true → s.inner.needs_pipeline_stack = false → s.inner.inverse (Coord.xy 0.0 0.0) ≠ .error .NoInverse

theorem q4_kinds_size (steps : Array (PipeStep α)) : (step_kinds (α := α) steps).size = steps.size := by
  unfold step_kinds
  simp only [id_run, id_pure]
  have one : ∀ (l : Array Int) (f : Int → Array (IoKind × IoKind) → Id (ForInStep (Array (IoKind × IoKind)))) (init : Array (IoKind × IoKind)),
      init.size = steps.size → (∀ i s, s.size = steps.size → ∃ s', f i s = .yield s' ∧ s'.size = steps.size) → (Id.run (forIn l init f)).size = steps.size := by
    intro l f init h0 hf
    exact array_inv l init f (fun _ s => s.size = steps.size) (fun s => s.size = steps.size) h0 (fun _ h => h) (fun i _ s hs => .inr (hf _ s hs))
  refine one _ _ _ (one _ _ _ (by simp) ?_) ?_
  all_goals
    intro i s hs
    split
    · exact ⟨_, rfl, by rw [setIdx_size]; exact hs⟩
    · exact ⟨_, rfl, hs⟩

theorem q4_all {ε β : Type} (P : β → Prop) (l : Array β) (f : β → PUnit.{1} → Except ε (ForInStep PUnit.{1})) (r : PUnit.{1})
    (hf : ∀ b t, f b ⟨⟩ = .ok t → t = .yield ⟨⟩ ∧ P b) (h : forIn l ⟨⟩ f = .ok r) : ∀ b ∈ l, P b := by
  rw [← Array.forIn_toList] at h
  have : ∀ l : List β, forIn l ⟨⟩ f = .ok r → ∀ b ∈ l, P b := by
    intro l
    induction l with
    | nil => intro _ b hb; cases hb
    | cons a l ih =>
      intro h
      rw [List.forIn_cons] at h
      obtain ⟨t, h1, h2⟩ := bind_ok h
      obtain ⟨rfl, pa⟩ := hf a t h1
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact pa
      · exact ih h2 b hb
  intro b hb
  exact this l.toList h b (by simpa using hb)

theorem q4_tail (steps : Array (PipeStep α)) (f : Array (PipeStep α) → Except CreateError (Pipeline α)) (Q : Prop) (p : Pipeline α) (hf : ∀ s, f s = .ok p → Q) (b : Bool)
    (h : (if b = true then
        (forIn (Rs.rangeI 0 (Int.ofNat steps.reverse.size)) steps.reverse fun i steps =>
          pure (ForInStep.yield (Rs.setIdx steps i ({ Rs.idx steps i with inverted := !(Rs.idx steps i).inverted } : PipeStep α)))) >>= f
      else f steps) = .ok p) : Q := by
  rcases pick h with h | h
  · obtain ⟨s, _, h2⟩ := bind_ok h
    exact hf s h2
  · exact hf _ h

theorem q4_window (k : Array (IoKind × IoKind)) (i : ℕ) (hi : i + 1 < k.size)
    (h : ∀ b ∈ (Rs.windowsA k 2).mapIdx fun j x => ((j : Int), x), kinds_compatible (α := α) (Rs.idx b.2 0).2 (Rs.idx b.2 1).1 = true) :
    kinds_compatible (α := α) (Rs.idx k i).2 (Rs.idx k ((i + 1 : ℕ) : Int)).1 = true := by
  have m : ((i : Int), k.extract i (i + 2)) ∈ (Rs.windowsA k 2).mapIdx fun j x => ((j : Int), x) := by
    rw [Array.mem_mapIdx]
    refine ⟨i, by simp [Rs.windowsA]; omega, by simp [Rs.windowsA]⟩
  have q := h _ m
  have e0 : Rs.idx (k.extract i (i + 2)) 0 = Rs.idx k i := by
    rw [idx_eq _ _ (by simp; omega), idx_eq _ _ (by omega)]; simp
  have e1 : Rs.idx (k.extract i (i + 2)) 1 = Rs.idx k ((i + 1 : ℕ) : Int) := by
    rw [idx_eq _ _ (by simp; omega), idx_eq _ _ (by omega)]; simp
  rw [← e0, ← e1]
  exact q

/-- Every accepted pipeline runs the plans of its own steps, reads what its first step reads and writes what its last one writes; two steps that follow each other
speak of the same kind of coordinate, and a step used backwards has an inverse. -/
theorem q4_pipeline_built (definition : String) (force : Gen.proj.ForceOver) (unknown : UnknownKeys) (p : Pipeline α)
    (h : build_pipeline (α := α) definition force unknown = .ok p) : Q4Built p := by
  unfold build_pipeline build_pipeline.once at h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨header, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  rcases ha : Params.append (α := α) header "over" true with ⟨i, header'⟩
  rw [ha] at h
  rcases pick h with h | h
  all_goals
    obtain ⟨steps, -, h⟩ := bind_ok h
    refine q4_tail steps _ _ p ?_ _ h
    intro s hs
    obtain ⟨n, hs⟩ := refused hs
    obtain ⟨u1, h1, hs⟩ := bind_ok hs
    obtain ⟨u2, h2, hs⟩ := bind_ok hs
    cases hs
    have sz := q4_kinds_size s
    have pos : 0 < s.size := by
      rcases Nat.eq_zero_or_pos s.size with e | e
      · exact absurd (by simpa using e) n
      · exact e
    refine ⟨rfl, rfl, rfl, rfl, sz, ?_, ?_, ?_, ?_⟩
    · show (Option.map (fun kind : IoKind × IoKind => kind.1) (Rs.getO (step_kinds (α := α) s) 0)).getD IoKind.Any = _
      unfold Q4Kind
      rw [idx_eq _ _ (by simpa [sz] using pos)]
      simp [Rs.getO, sz, pos]
    · show (Option.map (fun kind : IoKind × IoKind => kind.2) (step_kinds (α := α) s).back?).getD IoKind.Any = _
      unfold Q4Kind
      have q : ((s.size - 1 : ℕ) : Int).toNat < (step_kinds (α := α) s).size := by omega
      rw [idx_eq _ _ q, Array.back?_eq_getElem?, sz, Array.getElem?_eq_getElem (by omega)]
      simp
    · intro i hi
      change i + 1 < s.size at hi
      have := q4_all (fun x : Int × Array (IoKind × IoKind) => kinds_compatible (α := α) (Rs.idx x.2 0).2 (Rs.idx x.2 1).1 = true) _ _ _ ?_ h2
      · exact q4_window (step_kinds (α := α) s) i (by rw [sz]; exact hi) this
      · intro b t ht
        obtain ⟨c, ht⟩ := refused ht
        cases ht
        exact ⟨rfl, by simpa using c⟩
    · intro x hx o v k e
      have := q4_all (fun x : PipeStep α => x.omit_fwd = false → x.inverted = true → x.inner.needs_pipeline_stack = false →
        x.inner.inverse (Coord.xy 0.0 0.0) ≠ .error .NoInverse) _ _ _ ?_ h1
      · exact this x hx o v k e
      · intro b t ht
        by_cases c : (b.omit_fwd = true ∨ ¬ b.inverted = true) ∨ b.inner.needs_pipeline_stack = true
        · rw [ite_eq_left c] at ht
          cases ht
          refine ⟨rfl, fun o v k => ?_⟩
          rw [o, v, k] at c
          simp at c
        · rw [ite_eq_right c] at ht
          obtain ⟨c', ht⟩ := refused ht
          cases ht
          refine ⟨rfl, fun _ _ _ q => c' ?_⟩
          show (match b.inner.inverse (Coord.xy 0.0 0.0) with | .error TransformError.NoInverse => true | _ => false) = true
          rw [q]

end ProjModel.Q4Pipeline
