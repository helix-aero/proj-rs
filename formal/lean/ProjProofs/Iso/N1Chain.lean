import ProjProofs.LemmasC
import ProjProofs.Iso.M5Ops
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the chains made of candidates -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Chain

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

/-- A loop that may stop early with an answer. -/
theorem Ok.search {ε β σ : Type} {P : σ → Prop} {Q : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (hq : ∀ s, P s → Q s) (step : ∀ x ∈ a, ∀ s, P s → Ok (fun t => (∃ s', t = .done s' ∧ Q s') ∨ (∃ s', t = .yield s' ∧ P s')) (f x s)) :
    Ok Q (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) Q h0 hq ?_ hv
  intro i hi s t hs ht
  rcases step _ (Array.getElem_mem hi) s hs t ht with ⟨s', rfl, h⟩ | ⟨s', rfl, h⟩ <;> exact h

variable {α : Type} [Num α]

/-- The operations through a third CRS that the search `search` finds between two CRS. -/
def Found (r : Unit → Gen.crs.ignf_definition.Cycle α) (search : IntermediateSearch) (source target : Crs α)
    (context inner : CoordinateOperationContext α) (l : Array (CoordinateOperation α)) : Prop :=
  match search with
  | .Datums => (r ()).part1.iso19111_factory_datum_based_intermediate_operations source target inner = .ok l
  | .CrsCodes => (r ()).part1.iso19111_factory_registered_intermediates source target context = .ok l

/-- A chain of two: the first from the source to a CRS of the registry on the same datum, the second from that CRS to the target. -/
def Through (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α)
    (datum : String × String) (search : IntermediateSearch) (candidate : Crs α) (o : CoordinateOperation α) : Prop :=
  candidate ∈ (r ()).part1.iso19111_factory_candidate_geodetic_crs context.db context.authority datum source
    ∧ axis_count candidate = axis_count source ∧ (geographic_of source).isSome = (geographic_of candidate).isSome
    ∧ equiv.same_geodetic_datum candidate target = false
    ∧ ∃ inner firsts seconds, (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates (CoordinateOperationFactory.create (α := α)) source candidate inner = .ok firsts
      ∧ Found r search candidate target context inner seconds
      ∧ ∃ first ∈ firsts, ∃ second ∈ seconds, o = (r ()).part0.iso19111_compound_compute_metadata_unchecked #[first, second]

theorem through_candidates_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α)
    (search : IntermediateSearch) :
    Ok (fun l => l = #[] ∨ ∃ datum candidate, (r ()).part1.iso19111_factory_datum_identity source context.db = some datum
      ∧ ∀ o ∈ l, Through r source target context datum search candidate o) (intermediate_through_candidates.once r source target context search) := by
  unfold intermediate_through_candidates.once
  extract_lets origin axes inner0 inner res0
  split
  swap
  · exact Ok.pure (Or.inl rfl)
  refine Ok.ite (fun _ => Ok.pure (Or.inl rfl)) (fun _ => ?_)
  split
  swap
  · exact Ok.pure (Or.inl rfl)
  rename_i datum hd
  let Right := fun l : Array (CoordinateOperation α) => ∃ datum candidate, (r ()).part1.iso19111_factory_datum_identity source context.db = some datum
      ∧ ∀ o ∈ l, Through r source target context datum search candidate o
  refine Ok.bind (fun s hs => ?_)
  have good : ∀ l, s.1 = some l → Right l := by
    refine Ok.search (P := fun s : Option (Array (CoordinateOperation α)) × Unit => s.1 = none)
      (Q := fun s : Option (Array (CoordinateOperation α)) × Unit => ∀ l, s.1 = some l → Right l) _ _ _ rfl
      (fun s h l e => by rw [h] at e; cases e) ?_ s hs
    intro candidate hc s _
    clear_value origin inner
    have next : Ok (fun t => (∃ s' : Option (Array (CoordinateOperation α)) × Unit, t = .done s' ∧ ∀ l, s'.1 = some l → Right l)
        ∨ (∃ s' : Option (Array (CoordinateOperation α)) × Unit, t = .yield s' ∧ s'.1 = none))
        (Pure.pure (ForInStep.yield (none, ())) : Except FactoryError _) := Ok.pure (Or.inr ⟨_, rfl, rfl⟩)
    extract_lets ids same_authority
    refine Ok.ite (fun _ => next) (fun k => Ok.ite (fun _ => next) (fun d => ?_))
    let All := fun s : Array (CoordinateOperation α) => ∀ o ∈ s, Through r source target context datum search candidate o
    cases search
    all_goals
     refine Ok.bind (fun seconds h2 => Ok.ite (fun _ => next) (fun _ => Ok.bind (fun firsts h1 => Ok.bind (fun res hr => ?_))))
     refine Ok.ite (fun _ => Ok.pure (Or.inl ⟨_, rfl, ?_⟩)) (fun _ => next)
     intro l e
     cases e
     refine ⟨datum, candidate, hd, ?_⟩
     refine Ok.loop (P := All) _ _ _
       (fun o ho => absurd ho (Array.not_mem_empty o)) ?_ res hr
     intro first hf s hs
     refine Ok.bind (fun s' hs' => Ok.next ?_)
     refine Ok.loop (P := All) _ _ _
       hs ?_ s' hs'
     intro second hg s hs
     refine Ok.next ?_
     intro o ho
     rcases Array.mem_push.mp ho with ho | rfl
     · exact hs o ho
     · have k := not_or.mp k
       have k' := not_or.mp k.1
       exact ⟨hc, not_not.mp k'.2, not_not.mp k.2, by simpa using d, inner, firsts, seconds, h1, h2, first, hf, second, hg, rfl⟩
  dsimp only
  split
  · rename_i l e
    exact Ok.pure (Or.inr (good _ e))
  · exact Ok.pure (Or.inl rfl)

/-- When the source is not in the registry: nothing, or chains that all go through one CRS of the registry with the datum of the source, its
number of axes and its kind, whose datum is not that of the target. Each is an operation from the source to that CRS, then one from that CRS
to the target. -/
theorem n1_intermediate_through_candidates (source target : Crs α) (context : CoordinateOperationContext α)
    (search : IntermediateSearch) (l : Array (CoordinateOperation α)) (h : intermediate_through_candidates source target context search = .ok l) :
    l = #[] ∨ ∃ datum candidate, datum_identity.once (Gen.crs.ignf_definition.deep 999999) source context.db = some datum
      ∧ ∀ o ∈ l, Through (Gen.crs.ignf_definition.deep Rs.loopFuel) source target context datum search candidate o :=
  through_candidates_once (Gen.crs.ignf_definition.deep (999999 + 1)) source target context search l h

/-- The registered operations through a third CRS, for every pair. With both CRS in the registry, they are those of the join on the two codes,
filtered. A CRS that is not in it is replaced by one CRS of its datum, always the same one for all the answers; when it is the target, the chains
are found from it and turned round. -/
theorem n1_registered_intermediates (source target : Crs α) (context : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : registered_intermediates source target context = .ok l) :
    (registry_identity.once (Gen.crs.ignf_definition.deep 999999) source context = none ∧ (l = #[]
      ∨ ∃ datum candidate, datum_identity.once (Gen.crs.ignf_definition.deep 999998) source context.db = some datum
        ∧ ∀ o ∈ l, Through (Gen.crs.ignf_definition.deep 999999) source target context datum .CrsCodes candidate o))
    ∨ (registry_identity.once (Gen.crs.ignf_definition.deep 999999) source context ≠ none
      ∧ registry_identity.once (Gen.crs.ignf_definition.deep 999999) target context = none
      ∧ ∃ m, l = m.map CoordinateOperation.inverse ∧ (m = #[]
        ∨ ∃ datum candidate, datum_identity.once (Gen.crs.ignf_definition.deep 999998) target context.db = some datum
          ∧ ∀ o ∈ m, Through (Gen.crs.ignf_definition.deep 999999) target source context datum .CrsCodes candidate o))
    ∨ (registry_identity.once (Gen.crs.ignf_definition.deep 999999) source context ≠ none
      ∧ registry_identity.once (Gen.crs.ignf_definition.deep 999999) target context ≠ none
      ∧ ∃ codes, crs_codes_intermediate_operations.once (Gen.crs.ignf_definition.deep 999999) source target context .Operations = .ok codes
        ∧ l = filter_only.once (Gen.crs.ignf_definition.deep 999999) codes source target context) := by
  change registered_intermediates.once (Gen.crs.ignf_definition.deep (999999 + 1)) source target context = .ok l at h
  unfold registered_intermediates.once at h
  change (if (registry_identity.once (Gen.crs.ignf_definition.deep 999999) source context).isNone = true then _ else _) = _ at h
  split at h
  · next hs =>
    refine Or.inl ⟨by simpa using hs, ?_⟩
    exact through_candidates_once (Gen.crs.ignf_definition.deep (999998 + 1)) source target context .CrsCodes _ h
  · next hs =>
    have hs' : registry_identity.once (Gen.crs.ignf_definition.deep 999999) source context ≠ none := by simpa using hs
    change (if (registry_identity.once (Gen.crs.ignf_definition.deep 999999) target context).isNone = true then _ else _) = _ at h
    split at h
    · next ht =>
      refine Or.inr (Or.inl ⟨hs', by simpa using ht, ?_⟩)
      obtain ⟨m, hm, h⟩ := LotC.bind_eq_ok h
      cases h
      exact ⟨m, rfl, through_candidates_once (Gen.crs.ignf_definition.deep (999998 + 1)) target source context .CrsCodes _ hm⟩
    · next ht =>
      obtain ⟨codes, hc, h⟩ := LotC.bind_eq_ok h
      cases h
      exact Or.inr (Or.inr ⟨hs', by simpa using ht, codes, hc, rfl⟩)

/-- The registry operations between a 2D geographic CRS and a vertical one, looked for from the 3D form of the first, are given back between
the two CRSs asked for: each goes from the source to the target. -/
theorem n1_promoted_registry_vertical (source target : Crs α) (boxes : Option (BoundingBox α) × Option (BoundingBox α))
    (context : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : promoted_registry_vertical source target boxes context = .ok l) :
    ∀ o ∈ l, bound_ops.operation_source o = some source ∧ bound_ops.operation_target o = some target := by
  unfold promoted_registry_vertical at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h
  have empty : ∀ o ∈ (#[] : Array (CoordinateOperation α)), bound_ops.operation_source o = some source ∧ bound_ops.operation_target o = some target :=
    fun o ho => absurd ho (Array.not_mem_empty o)
  refine (?_ : Ok (fun l : Array (CoordinateOperation α) => ∀ o ∈ l,
    bound_ops.operation_source o = some source ∧ bound_ops.operation_target o = some target) _) l h
  unfold promoted_registry_vertical.once
  extract_lets is2d t0 rest t1 t2
  have rest_ok : ∀ u p, Ok (fun l => ∀ o ∈ l, bound_ops.operation_source o = some source ∧ bound_ops.operation_target o = some target) (rest u p) := by
    intro u p
    obtain ⟨a, b⟩ := p
    dsimp -zeta only [rest]
    split
    · refine Ok.bind (fun found _ => Ok.pure ?_)
      intro o ho
      obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp ho
      exact Gen.iso19111.bound_ops.m5_set_endpoints_ends x source target
    · exact Ok.pure empty
  exact Ok.ite (fun _ => rest_ok () t1) (fun _ => Ok.ite (fun _ => rest_ok () t2) (fun _ => Ok.pure empty))

/-- Between two epochs, the point motion of a pivot is on one side at most, and on none when the epochs do not differ. -/
theorem n1_pivot_epoch_changes (factory : CoordinateOperationFactory) (left right : Crs α) (epochs : Epochs α)
    (context : CoordinateOperationContext α) (a b : Array (CoordinateOperation α))
    (h : pivot_epoch_changes factory left right epochs context = .ok (a, b)) :
    (a = #[] ∨ b = #[]) ∧ (epochs.differing = none → a = #[] ∧ b = #[]) := by
  unfold pivot_epoch_changes at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h
  refine (?_ : Ok (fun p : Array (CoordinateOperation α) × Array (CoordinateOperation α) => (p.1 = #[] ∨ p.2 = #[])
    ∧ (epochs.differing = none → p.1 = #[] ∧ p.2 = #[])) _) (a, b) h
  unfold pivot_epoch_changes.once
  refine Ok.ite (fun _ => Ok.pure ⟨Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩) (fun n => ?_)
  have n : epochs.differing ≠ none := fun e => n (by rw [e]; rfl)
  refine Ok.bind (fun _ _ => Ok.ite (fun _ => Ok.bind (fun _ _ => Ok.pure ⟨Or.inr rfl, fun e => absurd e n⟩)) (fun _ => ?_))
  exact Ok.bind (fun _ _ => Ok.ite (fun _ => Ok.bind (fun _ _ => Ok.pure ⟨Or.inl rfl, fun e => absurd e n⟩))
    (fun _ => Ok.pure ⟨Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩))

/-- The CRSs of the registry on the datum of a CRS: the rows the database answers, in order, or the identity of the CRS itself when there is
no row; nothing without a datum of the registry. -/
theorem n1_crs_with_same_datum (db : DatabaseContext α) (crs : Crs α) (l : Array (String × String))
    (h : crs_with_same_datum db crs = .ok l) :
    (datum_identity.once (Gen.crs.ignf_definition.deep 999999) crs db = none ∧ l = #[])
      ∨ ∃ datum rows, datum_identity.once (Gen.crs.ignf_definition.deep 999999) crs db = some datum
        ∧ db.query "SELECT auth_name, code FROM geodetic_crs WHERE datum_auth_name = ? AND datum_code = ? AND deprecated = 0" #[datum.1, datum.2] = .ok rows
        ∧ l = if rows = #[] then #[identity_of crs] else rows.map fun row => ((Rs.idx row 0).text, (Rs.idx row 1).text) := by
  change crs_with_same_datum.once (Gen.crs.ignf_definition.deep (999999 + 1)) db crs = .ok l at h
  unfold crs_with_same_datum.once at h
  change (match datum_identity.once (Gen.crs.ignf_definition.deep 999999) crs db with | some (_, _) => _ | _ => _) = _ at h
  split at h
  · rename_i a c e
    obtain ⟨rows, hq, h⟩ := LotC.bind_eq_ok h
    refine Or.inr ⟨(a, c), rows, e, hq, ?_⟩
    dsimp only at h
    by_cases z : rows = #[]
    · subst z
      rw [ite_eq_left (by simp)] at h
      cases h
      simp
    · rw [ite_eq_right (by simpa using z)] at h
      cases h
      rw [ite_eq_right z]
  · rename_i n
    cases h
    refine Or.inl ⟨?_, rfl⟩
    cases e : datum_identity.once (Gen.crs.ignf_definition.deep 999999) crs db with
    | none => rfl
    | some p => exact absurd e (n p.1 p.2)

end ProjModel.N1Chain
