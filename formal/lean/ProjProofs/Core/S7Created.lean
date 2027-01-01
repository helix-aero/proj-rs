import ProjProofs.Core.TxCreate

/-! # The parameters an operation lists -/

set_option linter.unusedSectionVars false

namespace ProjModel.S7Created

open ProjModel Gen.engine TxCreate

variable {α : Type} [Num α]

/-- What a created operation lists: nothing for a chain of steps, else the items of one definition, whose `proj` is its name. -/
def Lists (op : Operation α) : Prop :=
  (op.name = "pipeline" ∧ op.parameters' (α := α) = #[]) ∨
    ∃ params : Params, op.parameters' (α := α) = params.listing (α := α) ∧ op.name = (params.text (α := α) "proj").getD ""

theorem s7_created_deep (n : ℕ) : ∀ (definition : String) (datum : DatumMode) (force : Gen.proj.ForceOver)
    (unknown : UnknownKeys) (op : Operation α),
    (Gen.crs.ignf_definition.deep (α := α) n ()).part0.engine_Operation_create_with definition datum force unknown = .ok op → Lists op := by
  induction n with
  | zero => intro _ _ _ _ _ h; exact nomatch h
  | succ n ih =>
    intro definition datum force unknown op h
    change Operation.create_with.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition datum force unknown = .ok op at h
    unfold Operation.create_with.once at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨o, -, h⟩ := bind_ok h
    cases o with
    | some step => cases h; exact .inl ⟨rfl, rfl⟩
    | none =>
      obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨params, -, h⟩ := bind_ok h
      obtain ⟨-, h⟩ := refused h
      have last : ∀ (params : Params) (step : Except CreateError (Step α)),
          (step >>= fun step => pure (Operation.mk step ((params.text (α := α) "proj").getD "") (Gen.context.Context.new (α := α))
            (params.listing (α := α)) (reads_height (α := α) ((params.text (α := α) "proj").getD "")))) = .ok op → Lists op := by
        intro params step h
        obtain ⟨_, -, h⟩ := bind_ok h
        cases h
        exact .inr ⟨params, rfl, rfl⟩
      rcases pick h with h | h
      · obtain ⟨_, -, h⟩ := bind_ok h
        cases h; exact .inl ⟨rfl, rfl⟩
      rcases pick h with h | h
      · exact ih _ _ _ _ _ h
      rcases ha : Params.append (α := α) params "over" true with ⟨i, params'⟩
      rw [ha] at h
      rcases pick h with h | h
      all_goals
        obtain ⟨_, -, h⟩ := bind_ok h
        rcases pick h with h | h
        · obtain ⟨_, -, h⟩ := bind_ok h
          obtain ⟨n, h⟩ := refused h
          obtain ⟨f, -, h⟩ := bind_ok h
          rcases pick h with h | h <;> exact last _ _ h
        · obtain ⟨n, h⟩ := refused h
          obtain ⟨f, -, h⟩ := bind_ok h
          rcases pick h with h | h <;> exact last _ _ h

/-- Every operation created lists either nothing, and is then a chain of steps, or the items of one definition in their order, each with its text and its mark of use, `proj` giving
the name of the operation. A change of context leaves the list as it is. -/
theorem s7_operation_parameters (definition : String) (datum : DatumMode) (force : Gen.proj.ForceOver) (unknown : UnknownKeys) (op : Operation α)
    (h : Operation.create_with (α := α) definition datum force unknown = .ok op) (context : Gen.context.Context) :
    ((op.name = "pipeline" ∧ op.parameters' (α := α) = #[]) ∨
      ∃ params : Params, op.parameters' (α := α) = params.items.map (fun i => ⟨i.text, i.used⟩) ∧ op.name = (params.text (α := α) "proj").getD "") ∧
      (op.set_context (α := α) context).parameters' (α := α) = op.parameters' (α := α) :=
  ⟨s7_created_deep (Rs.loopFuel + 1) definition datum force unknown op h, rfl⟩

end ProjModel.S7Created
