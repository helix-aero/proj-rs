import ProjProofs.LemmasC
import ProjProofs.Iso.M2Grids
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the chains through an intermediate datum -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Datum

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

/-- What is known of the value of a computation when it does not fail. -/
def Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

theorem Ok.bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Ok P (k v)) : Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

theorem Ok.pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

theorem Ok.ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Ok P x) (h2 : ¬ c → Ok P y) :
    Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

/-- A loop that keeps `P` and never stops early. -/
def Stays {σ : Type} (P : σ → Prop) (t : ForInStep σ) : Prop := ∃ s, t = .yield s ∧ P s

theorem Ok.loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Ok (Stays P) (f x s)) : Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  obtain ⟨s', rfl, h⟩ := step _ (Array.getElem_mem hi) s hs t ht
  exact h

theorem Ok.next {ε σ : Type} {P : σ → Prop} {s : σ} (h : P s) : Ok (Stays P) (Pure.pure (ForInStep.yield s) : Except ε _) :=
  Ok.pure ⟨s, rfl, h⟩

variable {α : Type} [Num α]

/-- The operation registered under a table, an authority and a code, with the grid names the context asks for. -/
def Registered (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (table auth code : String)
    (o : CoordinateOperation α) : Prop :=
  (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed (AuthorityFactory.create context.db auth) code
    .Allow context.alternative_grid_names table = .ok o

/-- The grids of an operation are all at hand. -/
def GridsAtHand (context : CoordinateOperationContext α) (o : CoordinateOperation α) : Prop :=
  ∃ g, o.grids_needed context.db context.grid_availability = .ok g ∧ g.all (fun grid => grid.info.available) = true

theorem without_missing (context : CoordinateOperationContext α) (P : CoordinateOperation α → Prop) (a l : Array (CoordinateOperation α))
    (ha : ∀ o ∈ a, P o) (h : without_missing_grids a context = .ok l) :
    ∀ o ∈ l, P o ∧ (context.discards_missing_grids = true → GridsAtHand context o) := by
  intro o ho
  have k := M2.without_missing_grids_ok context a l h
  by_cases d : context.discards_missing_grids = true
  · have k := k.1 d
    exact ⟨ha o (Array.mem_toList_iff.mp (k.1.subset (Array.mem_toList_iff.mpr ho))), fun _ => k.2 o ho⟩
  · have k := k.2 (by simpa using d)
    subst k
    exact ⟨ha o ho, fun k => absurd k d⟩

/-- An operation of the registry, as it is registered or inverted, that does not go between the source and the target already. -/
def Side (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (source_id target_id : String × String)
    (o : CoordinateOperation α) : Prop :=
  ∃ table auth code registered, Registered r context table auth code registered ∧ useless_pivot registered source_id target_id = false
    ∧ (o = registered ∨ o = registered.inverse)

/-- What goes between two CRSs in a chain: nothing when they are equivalent, otherwise the operation `create_operation` answers for them. -/
def Gap (r : Unit → Gen.crs.ignf_definition.Cycle α) (a b : Crs α) (l : List (CoordinateOperation α)) : Prop :=
  (a.is_equivalent_to_with b .Equivalent = true ∧ l = []) ∨ (¬ a.is_equivalent_to_with b .Equivalent = true
    ∧ ∃ step, (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_operation (CoordinateOperationFactory.create (α := α)) a b
        = .ok (some step) ∧ l = [step])

/-- A chain from the source to the target through two registered operations, without a hole: wherever two ends that follow each other are not
equivalent, there is an operation between them. -/
def Linked (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α)
    (o : CoordinateOperation α) : Prop :=
  ∃ source_id target_id op1 op2, Side r context source_id target_id op1 ∧ Side r context source_id target_id op2
    ∧ ∃ s1 t1 s2 t2, op1.source_crs = some s1 ∧ op1.target_crs = some t1 ∧ op2.source_crs = some s2 ∧ op2.target_crs = some t2
    ∧ ∃ before between after, Gap r source s1 before ∧ Gap r t1 s2 between ∧ Gap r t2 target after
      ∧ o = (r ()).part0.iso19111_compound_compute_metadata_unchecked (before ++ [op1] ++ between ++ [op2] ++ after).toArray

theorem datum_based_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α)
    (known : context.has_guard (GUARD_DATUM_INTERMEDIATE (α := α)) = true ∨ ((r ()).part1.iso19111_factory_registry_identity source context ≠ none
      ∧ (r ()).part1.iso19111_factory_registry_identity target context ≠ none)) :
    Ok (fun l => ∀ o ∈ l, Linked r source target context o ∧ (context.discards_missing_grids = true → GridsAtHand context o))
      (datum_based_intermediate_operations.once r source target context) := by
  unfold datum_based_intermediate_operations.once
  have empty : ∀ o ∈ (#[] : Array (CoordinateOperation α)), Linked r source target context o
      ∧ (context.discards_missing_grids = true → GridsAtHand context o) := fun o ho => absurd ho (Array.not_mem_empty o)
  extract_lets source_ids target_ids source_id target_id db nad sql0 params0 more from0 skip cand0 operation_of inst0 ta pairs0 pub_of spub tpub
    tpair ancient cutoff older res0 factory tb rest
  have found : ∀ x o, operation_of x = some o → ∃ table auth code, Registered r context table auth code o
      ∧ useless_pivot o source_id target_id = false := by
    intro x o h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨x.table, x.auth, x.code, ?_⟩
    dsimp only at h
    split at h
    · rename_i u
      cases h
      refine ⟨?_, by simpa using u⟩
      unfold Registered
      revert hg
      change Except.toOption ((r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed (AuthorityFactory.create context.db x.auth)
        x.code .Allow context.alternative_grid_names x.table) = some _ → _
      generalize (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed (AuthorityFactory.create context.db x.auth)
        x.code .Allow context.alternative_grid_names x.table = y
      intro hg
      cases y <;> cases hg; rfl
    · cases h
  have rest_ok : ∀ u, Ok (fun l => ∀ o ∈ l, Linked r source target context o
      ∧ (context.discards_missing_grids = true → GridsAtHand context o)) (rest u) := by
    intro u
    clear_value source_id target_id nad sql0 params0 more from0 skip cand0 ta older factory operation_of tb
    dsimp -zeta only [rest]
    refine Ok.ite (fun _ => Ok.pure empty) (fun _ => Ok.ite (fun _ => Ok.pure empty) (fun _ => ?_))
    refine Ok.bind (fun source_list _ => Ok.bind (fun target_list _ => Ok.ite (fun _ => Ok.pure empty) (fun _ => ?_)))
    refine Ok.bind (fun allowed _ => Ok.bind (fun q _ => Ok.bind (fun rows _ => Ok.bind (fun maps _ => ?_))))
    cases crs_extents_of context source target with | mk es et =>
    refine Ok.bind (fun candidates _ => Ok.bind (fun instantiable hi => ?_))
    have hi : ∀ x ∈ instantiable, operation_of x.1 = some x.2.2.1 ∧ operation_of x.2.1 = some x.2.2.2 := by
      refine Ok.loop (P := fun s : Array (DatumTrfm α × DatumTrfm α × CoordinateOperation α × CoordinateOperation α) =>
        ∀ x ∈ s, operation_of x.1 = some x.2.2.1 ∧ operation_of x.2.1 = some x.2.2.2) _ _ _
        (fun o ho => absurd ho (Array.not_mem_empty o)) ?_ instantiable hi
      rintro ⟨first, second⟩ _ s hs
      dsimp only
      split
      · rename_i op1 op2 e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        refine Ok.next ?_
        intro x hx
        rcases Array.mem_push.mp hx with hx | rfl
        · exact hs x hx
        · exact ⟨e1, e2⟩
      · exact Ok.next hs
    extract_lets _ last
    have last_ok : ∀ u superseded, Ok (fun l => ∀ o ∈ l, Linked r source target context o
        ∧ (context.discards_missing_grids = true → GridsAtHand context o)) (last u superseded) := by
      intro u superseded
      dsimp -zeta only [last]
      refine Ok.bind (fun pairs hp => Ok.bind (fun result hr => ?_))
      have hp : ∀ x ∈ pairs, Side r context source_id target_id x.1 ∧ Side r context source_id target_id x.2 := by
        refine Ok.loop (P := fun s : Array (CoordinateOperation α × CoordinateOperation α) =>
          ∀ x ∈ s, Side r context source_id target_id x.1 ∧ Side r context source_id target_id x.2) _ _ _
          (fun o ho => absurd ho (Array.not_mem_empty o)) ?_ pairs hp
        rintro ⟨first, second, op1, op2⟩ hx s hs
        obtain ⟨h1, h2⟩ := hi _ hx
        obtain ⟨t1, a1, c1, g1, w1⟩ := found _ _ h1
        obtain ⟨t2, a2, c2, g2, w2⟩ := found _ _ h2
        have add : ∀ x : CoordinateOperation α × CoordinateOperation α, (x.1 = op1 ∨ x.1 = op1.inverse) → (x.2 = op2 ∨ x.2 = op2.inverse) →
            ∀ y ∈ s.push x, Side r context source_id target_id y.1 ∧ Side r context source_id target_id y.2 := by
          intro x k1 k2 y hy
          rcases Array.mem_push.mp hy with hy | rfl
          · exact hs y hy
          · exact ⟨⟨t1, a1, c1, op1, g1, w1, k1⟩, ⟨t2, a2, c2, op2, g2, w2, k2⟩⟩
        dsimp only
        refine Ok.ite (fun _ => Ok.next hs) (fun _ => Ok.ite (fun _ => Ok.ite (fun _ => Ok.next ?_) (fun _ => Ok.next ?_))
          (fun _ => Ok.ite (fun _ => Ok.next ?_) (fun _ => Ok.next ?_)))
        · exact add _ (Or.inr rfl) (Or.inr rfl)
        · exact add _ (Or.inr rfl) (Or.inl rfl)
        · exact add _ (Or.inl rfl) (Or.inr rfl)
        · exact add _ (Or.inl rfl) (Or.inl rfl)
      refine fun l hl => without_missing context _ result l ?_ hl
      refine Ok.loop (P := fun s : Array (CoordinateOperation α) => ∀ o ∈ s, Linked r source target context o) _ _ _
        (fun o ho => absurd ho (Array.not_mem_empty o)) ?_ result hr
      rintro ⟨op1, op2⟩ hx s hs
      obtain ⟨h1, h2⟩ := hp _ hx
      dsimp -zeta only
      split
      swap
      · exact Ok.next hs
      rename_i s1 t1 s2 t2 e
      simp only [Prod.mk.injEq] at e
      obtain ⟨es1, et1, es2, et2⟩ := e
      refine Ok.ite (fun _ => Ok.next hs) (fun _ => ?_)
      extract_lets close second first
      have close_ok : ∀ u steps before between after, Gap r source s1 before → Gap r t1 s2 between → Gap r t2 target after →
          steps.toList = before ++ [op1] ++ between ++ [op2] ++ after →
          Ok (Stays fun s : Array (CoordinateOperation α) => ∀ o ∈ s, Linked r source target context o) (close u steps) := by
        intro u steps before between after g1 g2 g3 e
        dsimp only [close]
        refine Ok.next ?_
        intro o ho
        rcases Array.mem_push.mp ho with ho | rfl
        · exact hs o ho
        · exact ⟨source_id, target_id, op1, op2, h1, h2, s1, t1, s2, t2, es1, et1, es2, et2, before, between, after, g1, g2, g3,
            by rw [← e]⟩
      have second_ok : ∀ u steps before between, Gap r source s1 before → Gap r t1 s2 between → steps.toList = before ++ [op1] ++ between →
          Ok (Stays fun s : Array (CoordinateOperation α) => ∀ o ∈ s, Linked r source target context o) (second u steps) := by
        intro u steps before between g1 g2 e
        clear_value close
        dsimp -zeta only [second]
        extract_lets steps'
        refine Ok.ite (fun n => Ok.bind (fun step hstep => ?_)) (fun n => close_ok () _ _ _ [] g1 g2 (Or.inl ⟨by simpa using n, rfl⟩) (by simp [steps', e]))
        split
        · rename_i step'
          exact close_ok () _ _ _ [step'] g1 g2 (Or.inr ⟨n, step', hstep, rfl⟩) (by simp [steps', e])
        · exact Ok.next hs
      have first_ok : ∀ u steps before, Gap r source s1 before → steps.toList = before →
          Ok (Stays fun s : Array (CoordinateOperation α) => ∀ o ∈ s, Linked r source target context o) (first u steps) := by
        intro u steps before g1 e
        clear_value close second
        dsimp -zeta only [first]
        extract_lets steps'
        refine Ok.ite (fun n => Ok.bind (fun step hstep => ?_)) (fun n => second_ok () _ _ [] g1 (Or.inl ⟨by simpa using n, rfl⟩) (by simp [steps', e]))
        split
        · rename_i step'
          exact second_ok () _ _ [step'] g1 (Or.inr ⟨n, step', hstep, rfl⟩) (by simp [steps', e])
        · exact Ok.next hs
      clear_value close second first
      refine Ok.ite (fun n => Ok.bind (fun step hstep => ?_)) (fun n => first_ok () _ [] (Or.inl ⟨by simpa using n, rfl⟩) rfl)
      split
      · rename_i step'
        exact first_ok () _ [step'] (Or.inr ⟨n, step', hstep, rfl⟩) rfl
      · exact Ok.next hs
    exact Ok.ite (fun _ => Ok.bind (fun _ _ => last_ok () _)) (fun _ => last_ok () _)
  refine Ok.ite (fun g => ?_) (fun _ => rest_ok ())
  obtain ⟨k1, k2⟩ := known.resolve_left g
  refine Ok.ite (fun n => absurd (Option.isNone_iff_eq_none.mp n) k1) (fun _ => ?_)
  exact Ok.ite (fun n => absurd (Option.isNone_iff_eq_none.mp n) k2) (fun _ => rest_ok ())

/-- Through an intermediate datum: every operation given back is a chain from the source to the target through two registered operations, each
as it is registered or inverted, and the chain has no hole: where an end does not match the next one, `create_operation` gave the operation
between them. When the missing grids are not wanted, all of its grids are at hand. This holds when the context bars another round of the
search or when both CRSs have an identity in the registry. -/
theorem n1_datum_based_intermediate_operations (source target : Crs α) (context : CoordinateOperationContext α)
    (known : context.has_guard (GUARD_DATUM_INTERMEDIATE (α := α)) = true
      ∨ (registry_identity.once (Gen.crs.ignf_definition.deep 999999) source context ≠ none
        ∧ registry_identity.once (Gen.crs.ignf_definition.deep 999999) target context ≠ none))
    (l : Array (CoordinateOperation α)) (h : datum_based_intermediate_operations source target context = .ok l) :
    ∀ o ∈ l, Linked (Gen.crs.ignf_definition.deep Rs.loopFuel) source target context o
      ∧ (context.discards_missing_grids = true → GridsAtHand context o) :=
  datum_based_once (Gen.crs.ignf_definition.deep (999999 + 1)) source target context known l h

end ProjModel.N1Datum
