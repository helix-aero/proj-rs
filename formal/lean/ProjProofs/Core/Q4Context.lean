import ProjProofs.LemmasC
import ProjProofs.Core.TxCreate
import ProjModel.Gen.api.context.s05
import ProjModel.Gen.engine.s16
import ProjModel.Gen.proj.proj_export.s01
import ProjModel.Gen.engine.s19

/-! # Closed contexts, operations made by each door, refusals of `+init=` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Context

open LotC

variable {α : Type} [Num α]

/-- A closed context touches no directory it was not given: its directory is the one of the builder, or none, and what is asked to be kept on disk is only kept when a
directory was given. Its address is the one given, or the default one. -/
theorem q4_closed_context (b : Gen.api.context.ContextBuilder) (h : b.hermetic = true) :
    (b.build (α := α)).user_directory = b.user_directory.getD "" ∧ (b.build (α := α)).endpoint = b.endpoint.getD (Gen.network.CDN_ENDPOINT (α := α)) ∧
      ((b.build (α := α)).cache = .Enabled ↔ b.cache = true ∧ b.user_directory ≠ none) := by
  obtain ⟨leg, her, net, ep, sp, ud, ca⟩ := b
  subst h
  unfold Gen.api.context.ContextBuilder.build Gen.api.context.Context.user_directory Gen.api.context.Context.endpoint Gen.api.context.Context.cache
    Gen.network.GridContext.hermetic' Gen.network.GridContext.defaults Gen.network.GridContext.cache_directory Gen.network.GridContext.chunk_cache
    Gen.network.GridContext.writable_directory
  cases ep <;> cases ud <;> cases ca <;> simp

/-- For a closed context, asking for a copy on disk and giving a directory, in either order, gives both; asking for it without a directory gives none. -/
theorem q4_closed_cache (b : Gen.api.context.ContextBuilder) (h : b.hermetic = true) (d : String) :
    ((b.user_directory' (α := α) d).cache' (α := α) .Enabled) = ((b.cache' (α := α) .Enabled).user_directory' (α := α) d) ∧
      (((b.user_directory' (α := α) d).cache' (α := α) .Enabled).build (α := α)).cache = .Enabled ∧
      (((b.user_directory' (α := α) d).cache' (α := α) .Enabled).build (α := α)).user_directory = d ∧
      (b.user_directory = none → ((b.cache' (α := α) .Enabled).build (α := α)).cache = .Disabled) := by
  have k := q4_closed_context (α := α) ((b.user_directory' (α := α) d).cache' (α := α) .Enabled) h
  refine ⟨rfl, k.2.2.2 ⟨rfl, by simp [Gen.api.context.ContextBuilder.cache', Gen.api.context.ContextBuilder.user_directory']⟩, k.1, fun n => ?_⟩
  have q := (q4_closed_context (α := α) (b.cache' (α := α) .Enabled) h).2.2
  cases e : ((b.cache' (α := α) .Enabled).build (α := α)).cache with
  | Disabled => rfl
  | Enabled => exact absurd n (q.1 e).2

/-- Whatever the door, an operation that is made has a name. -/
theorem q4_named (d : String) (wide : Gen.proj.ForceOver) (op : Gen.engine.Operation α)
    (h : Gen.engine.Operation.create d = .ok op ∨ Gen.engine.Operation.create_over d wide = .ok op ∨ Gen.engine.Operation.create_projection d = .ok op ∨
      Gen.engine.Operation.create_keeping_unknown d = .ok op ∨ Gen.engine.Operation.create_projection_keeping_unknown d = .ok op) : op.name ≠ "" := by
  rcases h with h | h | h | h | h
  · exact TxCreate.created_deep (α := α) Rs.loopFuel d _ _ _ op h
  · exact TxCreate.tx_created_has_name d _ _ _ op h
  · exact TxCreate.tx_created_has_name d _ _ _ op h
  · exact TxCreate.created_deep (α := α) Rs.loopFuel d _ _ _ op h
  · exact TxCreate.tx_created_has_name d _ _ _ op h

theorem q4_map_error {ε ε' β : Type} {c : ε'} {x : Except ε β} {e : ε'} (h : Except.mapError (fun _ => c) x = .error e) : e = c := by
  cases x with
  | error _ => cases h; rfl
  | ok _ => cases h

theorem q4_bind_error {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {e : ε} (h : (x >>= k) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ k a = .error e := by
  cases x with
  | error _ => cases h; exact .inl rfl
  | ok a => exact .inr ⟨a, rfl, h⟩

/-- A definition of the IGN is refused in two ways only: the database does not open, or the code is not one that has a PROJ string. -/
theorem q4_ignf_definition (code : String) (e : Gen.engine.CreateError) (h : Gen.crs.ignf_definition (α := α) code = .error e) :
    e = .Unsupported "proj.db" ∨ e = .IllegalValue "init" := by
  unfold Gen.crs.ignf_definition Gen.crs.ignf_definition.once at h
  rcases q4_bind_error h with h | ⟨_, _, h⟩
  · exact .inl (q4_map_error h)
  rcases q4_bind_error h with h | ⟨_, _, h⟩
  · exact .inr (q4_map_error h)
  exact .inr (q4_map_error h)

/-- Two versions of WKT are never written the same way. -/
theorem q4_convention (a b : Gen.proj.WktVersion) (h : Gen.proj.proj_export.convention (α := α) a = Gen.proj.proj_export.convention (α := α) b) : a = b := by
  revert h; cases a <;> cases b <;> simp [Gen.proj.proj_export.convention]

end ProjModel.Q4Context
