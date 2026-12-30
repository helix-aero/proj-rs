import ProjProofs.LemmasC
import ProjProofs.Iso.M2Grids
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the chains of two registered operations through a pivot -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Pivot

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

/-- The chain of the two registered operations a row names, each as it is registered or inverted; neither is one that already goes between
the source and the target. -/
def TwoOfRow (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α)
    (o : CoordinateOperation α) : Prop :=
  ∃ source_id target_id, (r ()).part1.iso19111_factory_registry_identity source context = some source_id
    ∧ (r ()).part1.iso19111_factory_registry_identity target context = some target_id ∧ source_id ≠ target_id
    ∧ ∃ sql params rows, context.db.query sql params = .ok rows ∧ ∃ row ∈ rows, ∃ first second,
      Registered r context (Rs.idx row 0).text (Rs.idx row 1).text (Rs.idx row 2).text first
      ∧ Registered r context (Rs.idx row 4).text (Rs.idx row 5).text (Rs.idx row 6).text second
      ∧ useless_pivot first source_id target_id = false ∧ useless_pivot second source_id target_id = false
      ∧ ∃ a b, (a = first ∨ a = first.inverse) ∧ (b = second ∨ b = second.inverse)
        ∧ o = (r ()).part0.iso19111_compound_compute_metadata_unchecked #[a, b]

theorem crs_codes_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α)
    (scope : PivotScope) (l : Array (CoordinateOperation α))
    (h : crs_codes_intermediate_operations.once r source target context scope = .ok l) :
    ∀ o ∈ l, TwoOfRow r source target context o ∧ (context.discards_missing_grids = true → GridsAtHand context o) := by
  unfold crs_codes_intermediate_operations.once at h
  have empty : ∀ o ∈ (#[] : Array (CoordinateOperation α)), TwoOfRow r source target context o
      ∧ (context.discards_missing_grids = true → GridsAtHand context o) := fun o ho => absurd ho (Array.not_mem_empty o)
  split at h
  swap
  · cases h; exact empty
  rename_i source_id target_id e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  split at h
  · cases h; exact empty
  rename_i ne
  extract_lets db source_key target_key all listed pivots t0 both geographic skip t3 date_of min_date criterion discard joins nothing sql0 params0 kept0 sql1
    sql2 jp at h
  have tail : ∀ u allowed, jp u allowed = .ok l → ∀ o ∈ l, TwoOfRow r source target context o
      ∧ (context.discards_missing_grids = true → GridsAtHand context o) := by
    intro u allowed h
    clear_value sql0 params0 sql1 sql2 criterion joins discard
    dsimp -zeta only [jp] at h
    cases crs_extents_of context source target with | mk es et =>
    extract_lets extra at h
    clear_value extra skip
    obtain ⟨s, hs, h⟩ := LotC.bind_eq_ok h
    refine without_missing context _ s l ?_ h
    refine Ok.loop (P := fun s : Array (CoordinateOperation α) => ∀ o ∈ s, TwoOfRow r source target context o) _ _ _
      (fun o ho => absurd ho (Array.not_mem_empty o)) ?_ s hs
    rintro ⟨on, wher, role, i1, i2⟩ _ ops good
    generalize hP : (Stays fun s : Array (CoordinateOperation α) => ∀ o ∈ s, TwoOfRow r source target context o) = P
    have next : ∀ s : Array (CoordinateOperation α), (∀ o ∈ s, TwoOfRow r source target context o) →
        Ok P (Pure.pure (ForInStep.yield s) : Except FactoryError _) := by rw [← hP]; exact fun s h => Ok.next h
    dsimp -zeta only
    extract_lets _ _ use find _ listed_only named_only _ _ joined joined'
    have use_ok : ∀ sql params rows, context.db.query sql params = .ok rows → ∀ u kept, (∀ row ∈ kept, row ∈ rows) → Ok P (use u kept) := by
      intro sql params rows hq u kept hk
      dsimp -zeta only [use]
      refine Ok.bind (fun s hs => next s ?_)
      refine Ok.loop (P := fun s : Array (CoordinateOperation α) => ∀ o ∈ s, TwoOfRow r source target context o) _ _ _ good ?_ s hs
      intro row hr s hs
      dsimp only
      split
      swap
      · exact Ok.next hs
      rename_i first second e
      obtain ⟨g1, g2⟩ := Prod.mk.inj e
      refine Ok.ite (fun _ => Ok.next hs) (fun use1 => Ok.ite (fun _ => Ok.next hs) (fun use2 => Ok.next ?_))
      intro o ho
      rcases Array.mem_push.mp ho with ho | rfl
      · exact hs o ho
      have some_ok : ∀ (x : Except FactoryError (CoordinateOperation α)) o, x.toOption = some o → x = .ok o := by
        intro x o h; cases x <;> cases h; rfl
      have u1 := not_or.mp use1
      refine ⟨source_id, target_id, e1, e2, ne, sql, params, rows, hq, row, hk row hr, first, second, some_ok _ _ g1, some_ok _ _ g2,
        by simpa using u1.1, by simpa using u1.2, _, _, ?_, ?_, rfl⟩
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
    have find_ok : ∀ u sql params, Ok P (find u sql params) := by
      intro u sql params
      clear_value use
      dsimp -zeta only [find]
      refine Ok.bind (fun rows hq => Ok.bind (fun kept hk => ?_))
      have sub : ∀ row ∈ kept, row ∈ rows := by
        refine Ok.loop (P := fun s : Array (Array (Cell α)) => ∀ row ∈ s, row ∈ rows) _ _ _
          (fun o ho => absurd ho (Array.not_mem_empty o)) ?_ kept hk
        intro row hr s hs
        dsimp only
        split
        · refine Ok.ite (fun _ => Ok.next hs) (fun _ => Ok.ite (fun _ => Ok.next hs) (fun _ => Ok.next ?_))
          intro x hx
          rcases Array.mem_push.mp hx with hx | rfl
          · exact hs x hx
          · exact hr
        · exact Ok.next hs
      refine Ok.ite (fun _ => use_ok _ _ rows hq () _ ?_) (fun _ => use_ok _ _ rows hq () _ sub)
      intro row hr
      exact sub row (Array.mem_filter.mp hr).1
    have listed_ok : ∀ u sql params, Ok P (listed_only u sql params) := by
      intro u sql params
      clear_value use find
      dsimp -zeta only [listed_only]
      exact Ok.ite (fun _ => Ok.bind (fun _ _ => find_ok () _ _)) (fun _ => find_ok () _ _)
    have named_ok : ∀ u sql params, Ok P (named_only u sql params) := by
      intro u sql params
      clear_value use find listed_only
      dsimp -zeta only [named_only]
      exact Ok.ite (fun _ => listed_ok () _ _) (fun _ => listed_ok () _ _)
    have joined_ok : ∀ u sql, Ok P (joined u sql) := by
      intro u sql
      clear_value use find listed_only named_only
      dsimp -zeta only [joined]
      exact Ok.ite (fun _ => named_ok () _ _) (fun _ => named_ok () _ _)
    have joined_ok' : ∀ u sql, Ok P (joined' u sql) := by
      intro u sql
      clear_value use find listed_only named_only joined
      dsimp -zeta only [joined']
      exact Ok.ite (fun _ => Ok.bind (fun _ _ => joined_ok () _)) (fun _ => joined_ok () _)
    exact Ok.ite (fun _ => joined_ok' () _) (fun _ => joined_ok' () _)
  split at h
  · obtain ⟨allowed, _, h⟩ := LotC.bind_eq_ok h
    exact tail () allowed h
  · exact tail () _ h

/-- Through a pivot of the registry: every operation given back is the chain of exactly two registered operations, both named by one row the
database answered, each as it is registered or inverted, and neither of them goes between the source and the target already. When the missing
grids are not wanted, all of its grids are at hand. Without an identity in the registry for each side, or with the same one, nothing. -/
theorem n1_crs_codes_intermediate_operations (source target : Crs α) (context : CoordinateOperationContext α)
    (scope : PivotScope) (l : Array (CoordinateOperation α))
    (h : crs_codes_intermediate_operations source target context scope = .ok l) :
    ∀ o ∈ l, TwoOfRow (Gen.crs.ignf_definition.deep Rs.loopFuel) source target context o
      ∧ (context.discards_missing_grids = true → GridsAtHand context o) :=
  crs_codes_once _ source target context scope l h

end ProjModel.N1Pivot
