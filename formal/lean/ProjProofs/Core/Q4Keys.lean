import ProjModel.Gen.engine.s16
import ProjModel.Gen.engine.s19

/-! # `engine`: what `keeping_unknown` changes

A definition accepted when unknown keys are refused is accepted when they are kept, and the operation is the same. Over any `Num`. -/

set_option linter.unusedSectionVars false

namespace ProjModel.Q4Keys

open Gen.engine

variable {α : Type} [Num α]

/-- Where the first answers, the second gives the same. -/
def Q4Le {ε β : Type} (x y : Except ε β) : Prop := ∀ r, x = .ok r → y = .ok r

theorem q4_le_refl {ε β : Type} (x : Except ε β) : Q4Le x x := fun _ h => h

theorem q4_le_bind {ε β γ : Type} {x y : Except ε β} {f g : β → Except ε γ} (h : Q4Le x y) (k : ∀ a, Q4Le (f a) (g a)) :
    Q4Le (x >>= f) (y >>= g) := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => rw [h a rfl]; exact k a r e

theorem q4_le_ite {ε β : Type} {c : Prop} [Decidable c] {a b a' b' : Except ε β} (h : Q4Le a a') (k : Q4Le b b') :
    Q4Le (if c then a else b) (if c then a' else b') := by
  split
  · exact h
  · exact k

theorem q4_le_list {ε β σ : Type} {f g : β → σ → Except ε (ForInStep σ)} (h : ∀ a s, Q4Le (f a s) (g a s)) (l : List β) (s : σ) :
    Q4Le (forIn l s f) (forIn l s g) := by
  induction l generalizing s with
  | nil => exact q4_le_refl _
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine q4_le_bind (h a s) fun t => ?_
    cases t with
    | done _ => exact q4_le_refl _
    | yield s => exact ih s

theorem q4_le_array {ε β σ : Type} {f g : β → σ → Except ε (ForInStep σ)} (h : ∀ a s, Q4Le (f a s) (g a s)) (l : Array β) (s : σ) :
    Q4Le (forIn l s f) (forIn l s g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]; exact q4_le_list h _ _

theorem q4_finish_step (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (params : Params) (frame : Frame α) :
    Q4Le (finish_step.once rec' name params frame .Refuse) (finish_step.once rec' name params frame .Keep) := by
  unfold finish_step.once
  refine q4_le_bind (q4_le_refl _) fun inner => ?_
  intro r h
  rw [ite_eq_left rfl] at h
  rw [ite_eq_right (by simp)]
  cases hc : check_keys (α := α) name params with
  | error _ => rw [hc] at h; cases h
  | ok _ => rw [hc] at h; exact h

theorem q4_build_pipeline (rec' : Unit → Gen.crs.ignf_definition.Cycle α)
    (h1 : ∀ name params frame, Q4Le ((rec' ()).part0.engine_finish_step name params frame .Refuse) ((rec' ()).part0.engine_finish_step name params frame .Keep))
    (d : String) (over : Gen.proj.ForceOver) :
    Q4Le (build_pipeline.once rec' d over .Refuse) (build_pipeline.once rec' d over .Keep) := by
  unfold build_pipeline.once
  extract_lets parts header header_words
  repeat' first
    | with_reducible exact q4_le_refl _
    | with_reducible exact h1 _ _ _
    | with_reducible refine q4_le_bind ?_ fun _ => ?_
    | with_reducible refine q4_le_ite ?_ ?_
    | with_reducible refine q4_le_array (fun _ _ => ?_) _ _

theorem q4_deep_pipeline (n : Nat) : (Gen.crs.ignf_definition.deep (α := α) (n + 1) ()).part0.engine_build_pipeline =
    fun d over unknown => build_pipeline.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) d over unknown := by
  rw [Gen.crs.ignf_definition.deep]

theorem q4_deep (n : Nat) :
    (∀ name params frame, Q4Le ((Gen.crs.ignf_definition.deep (α := α) n ()).part0.engine_finish_step name params frame .Refuse)
      ((Gen.crs.ignf_definition.deep (α := α) n ()).part0.engine_finish_step name params frame .Keep)) ∧
    (∀ d over, Q4Le ((Gen.crs.ignf_definition.deep (α := α) n ()).part0.engine_build_pipeline d over .Refuse)
      ((Gen.crs.ignf_definition.deep (α := α) n ()).part0.engine_build_pipeline d over .Keep)) ∧
    (∀ d datum over, Q4Le ((Gen.crs.ignf_definition.deep (α := α) n ()).part0.engine_Operation_create_with d datum over .Refuse)
      ((Gen.crs.ignf_definition.deep (α := α) n ()).part0.engine_Operation_create_with d datum over .Keep)) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun name params frame => q4_finish_step _ name params frame, fun d over => ?_, fun d datum over => ?_⟩
    · rw [q4_deep_pipeline]; exact q4_build_pipeline _ h1 d over
    · change Q4Le (Operation.create_with.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) d datum over .Refuse)
        (Operation.create_with.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) d datum over .Keep)
      unfold Operation.create_with.once
      repeat' first
        | with_reducible exact q4_le_refl _
        | with_reducible exact h1 _ _ _
        | with_reducible exact h2 _ _
        | with_reducible exact h3 _ _ _
        | with_reducible refine q4_le_bind ?_ fun _ => ?_
        | with_reducible refine q4_le_ite ?_ ?_
        | split

/-- `keeping_unknown` only accepts more: a definition accepted without it gives the same operation with it. -/
theorem q4_keeping_unknown (definition : String) (op : Operation α) :
    (Operation.create definition = .ok op → Operation.create_keeping_unknown definition = .ok op) ∧
      (Operation.create_projection definition = .ok op → Operation.create_projection_keeping_unknown definition = .ok op) ∧
      (∀ datum over, Operation.create_with definition datum over .Refuse = .ok op → Operation.create_with definition datum over .Keep = .ok op) :=
  ⟨(q4_deep (α := α) Rs.loopFuel).2.2 _ _ _ _, (q4_deep (α := α) (Rs.loopFuel + 1)).2.2 _ _ _ _,
    fun _ _ => (q4_deep (α := α) (Rs.loopFuel + 1)).2.2 _ _ _ _⟩

end ProjModel.Q4Keys
