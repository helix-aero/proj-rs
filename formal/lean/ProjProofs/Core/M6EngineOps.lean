import ProjProofs.LemmasC
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s04

/-! # `engine`: operations, as one step whatever it is

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6EngineOps

open Gen.engine LotC

variable {α : Type} [Num α]

/-- What goes in one way goes out the other way: the kind of the input of a step read backwards is that of its output. -/
theorem m6_kinds (s : Step α) (i : Bool) : kind_in i s = kind_out (!i) s := by
  unfold kind_in kind_out; cases i <;> rfl

/-- The input of an operation is an angle one way exactly when its output is the other way. -/
theorem m6_angular (o : Operation α) (i : Bool) : Operation.angular_input o i = Operation.angular_output o (!i) := by
  unfold Operation.angular_input Operation.angular_output; cases i <;> rfl

/-- Changing the context changes nothing else: same step, same parameters; the last one given is the one that stays. -/
theorem m6_set_context (o : Operation α) (c d : Gen.context.Context) :
    (Operation.set_context o c).step = o.step ∧ (Operation.set_context o c).parameters = o.parameters ∧
      Operation.context' (Operation.set_context o c) = c ∧ Operation.set_context (Operation.set_context o c) d = Operation.set_context o d :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An accepted definition of a known operation holds no key that is not a general one, one of the operation, or, for
`ob_tran`, one of the projection it turns; an operation that is not in the list is not checked. -/
theorem m6_check_keys (name : String) (p : Params) :
    (own_keys (α := α) name = none → check_keys (α := α) name p = .ok ()) ∧
    (∀ own, own_keys (α := α) name = some own → check_keys (α := α) name p = .ok () → ∀ k ∈ Params.keys (α := α) p,
      k ∈ GLOBAL_KEYS (α := α) ∨ k ∈ own ∨ (name = "ob_tran" ∧ ∃ q l, Params.text (α := α) p "o_proj" = some q ∧ own_keys (α := α) q = some l ∧ k ∈ l)) := by
  constructor
  · intro h; unfold check_keys; rw [h]; rfl
  · intro own h h2 k hk
    unfold check_keys at h2
    rw [h] at h2
    dsimp only at h2
    generalize hrot : (if name = "ob_tran" then _ else _ : Array String) = rot at h2
    obtain ⟨r, hr, -⟩ := bind_eq_ok h2
    obtain ⟨n, hn, rfl⟩ := Array.getElem_of_mem hk
    let Fine : String → Prop := fun k => k ∈ GLOBAL_KEYS (α := α) ∨ k ∈ own ∨
      (name = "ob_tran" ∧ ∃ q l, Params.text (α := α) p "o_proj" = some q ∧ own_keys (α := α) q = some l ∧ k ∈ l)
    refine array_inv_e _ _ _ _ (fun i _ => ∀ j (hj : j < (Params.keys (α := α) p).size), j < i → Fine (Params.keys (α := α) p)[j])
      (fun _ => ∀ j (hj : j < (Params.keys (α := α) p).size), Fine (Params.keys (α := α) p)[j]) (by intro j _ h; omega) (fun _ h j hj => h j hj hj) ?_ hr n hn
    intro i hi s t hs ht
    split at ht
    · next c =>
      have ht := Except.ok.inj ht; subst ht
      dsimp only
      intro j hj hji
      rcases Nat.lt_succ_iff_lt_or_eq.1 hji with h | rfl
      · exact hs j hj h
      · rcases c with (c | c) | c
        · exact .inl (by simpa using c)
        · exact .inr (.inl (by simpa using c))
        · right; right
          by_cases hnm : name = "ob_tran"
          · refine ⟨hnm, ?_⟩
            rw [← hrot, ite_eq_left hnm] at c
            cases hq : Params.text (α := α) p "o_proj" with
            | none => rw [hq] at c; simp at c
            | some q =>
              rw [hq] at c
              cases hl : own_keys (α := α) q with
              | none => rw [Option.bind_some, hl] at c; simp at c
              | some l => rw [Option.bind_some, hl] at c; exact ⟨q, l, rfl, hl, by simpa using c⟩
          · rw [← hrot, ite_eq_right hnm] at c; simp at c
    · cases ht

end ProjModel.M6EngineOps
