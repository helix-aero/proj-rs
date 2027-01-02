import ProjProofs.LemmasC
import ProjProofs.Iso.M2Database
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.factory.s19
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the lists read from the registry, and the identity of a CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Rows

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory Gen.iso19111.buildop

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

theorem Ok.loop_at {ε β σ : Type} {P : ℕ → σ → Prop} {Q : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P 0 init)
    (hq : ∀ s, P a.size s → Q s) (step : ∀ i (hi : i < a.size) s, P i s → Ok (Stays (P (i + 1))) (f a[i] s)) : Ok Q (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f P Q h0 hq ?_ hv
  intro i hi s t hs ht
  obtain ⟨s', rfl, h⟩ := step i hi s hs t ht
  exact h

theorem take_all {β : Type} (a : Array β) : a.toList.take a.size = a.toList := by
  rw [← Array.length_toList, List.take_length]

variable {α : Type} [Num α]

theorem mapError_ok {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

/-- An identification that carries a name, and as its only identifier the authority and the code asked for when neither is empty. -/
def Wears (i : Identified α) (f : AuthorityFactory α) (code name : String) (deprecated : Cell α) : Prop :=
  i.name = name ∧ i.deprecated = deprecated.flag ∧ (f.authority ≠ "" → code ≠ "" → i.identifiers = #[Identifier.new (α := α) f.authority code])

theorem wears {f : AuthorityFactory α} {code name remarks table : String} {deprecated : Cell α} {i : Identified α}
    (h : f.properties code name deprecated remarks table = .ok i) : Wears i f code name deprecated := by
  obtain ⟨a, b, _, _, c⟩ := M2.properties_spec f code name remarks table deprecated i h
  exact ⟨a, b, c⟩

/-- An ensemble is the one of a table: the geodetic one when the registry says so, the vertical one otherwise. A code that has no ensemble is an
error, never a frame under the name of an ensemble. -/
theorem n1_create_datum_ensemble (f : AuthorityFactory α) (code : String) :
    Ok (fun e => ∃ sql params rows row, f.db.query sql params = .ok rows ∧ Rs.getO rows 0 = some row
      ∧ (((Rs.idx row 0).text = "geodetic_datum" ∧ f.geodetic_datum code .Keep = .ok (.Ensemble e))
        ∨ ((Rs.idx row 0).text ≠ "geodetic_datum" ∧ f.vertical_datum code .Keep = .ok (.Ensemble e)))) (f.create_datum_ensemble code) := by
  unfold AuthorityFactory.create_datum_ensemble
  refine Ok.bind (fun rows hq => ?_)
  dsimp only
  split
  · rename_i row hr
    split
    · rename_i e
      refine Ok.bind (fun d hd => ?_)
      split
      · exact Ok.pure ⟨_, _, rows, row, hq, hr, Or.inl ⟨e, hd⟩⟩
      · intro v hv; cases hv
    · rename_i e
      refine Ok.bind (fun d hd => ?_)
      split
      · exact Ok.pure ⟨_, _, rows, row, hq, hr, Or.inr ⟨e, hd⟩⟩
      · intro v hv; cases hv
  · intro v hv; cases hv

/-- A datum of the registry is of the kind that its table says. -/
theorem n1_create_datum (f : AuthorityFactory α) (code : String) :
    Ok (fun d => ∃ sql params rows row, f.db.query sql params = .ok rows ∧ Rs.getO rows 0 = some row
      ∧ (((Rs.idx row 0).text = "geodetic_datum" ∧ ∃ x, d = .Geodetic x)
        ∨ ((Rs.idx row 0).text = "vertical_datum" ∧ ∃ x, d = .Vertical x)
        ∨ ((Rs.idx row 0).text ≠ "geodetic_datum" ∧ (Rs.idx row 0).text ≠ "vertical_datum" ∧ ∃ x, d = .Engineering x ∧ f.create_engineering_datum code = .ok x)))
      (f.create_datum code) := by
  unfold AuthorityFactory.create_datum AuthorityFactory.create_datum.once
  refine Ok.bind (fun rows hq => ?_)
  dsimp only
  split
  · rename_i row hr
    split
    · rename_i e
      exact Ok.bind (fun d hd => Ok.pure ⟨_, _, rows, row, hq, hr, Or.inl ⟨e, d, rfl⟩⟩)
    · rename_i e
      exact Ok.bind (fun d hd => Ok.pure ⟨_, _, rows, row, hq, hr, Or.inr (Or.inl ⟨e, d, rfl⟩)⟩)
    · rename_i e1 e2
      exact Ok.bind (fun d hd => Ok.pure ⟨_, _, rows, row, hq, hr, Or.inr (Or.inr ⟨e1, e2, d, rfl, hd⟩)⟩)
  · intro v hv; cases hv

/-- An engineering CRS of the registry: name, code asked for, the coordinate system and the datum its row names. -/
theorem n1_create_engineering_crs (f : AuthorityFactory α) (code : String) :
    Ok (fun c : EngineeringCRS α => ∃ sql row, f.one sql code = .ok row ∧ Wears c.identified f code (Rs.idx row 0).text (Rs.idx row 5)
      ∧ (f.child (Rs.idx row 1).text).create_coordinate_system (Rs.idx row 2).text = .ok c.coordinate_system
      ∧ (f.child (Rs.idx row 3).text).create_engineering_datum (Rs.idx row 4).text = .ok c.datum) (f.create_engineering_crs code) := by
  unfold AuthorityFactory.create_engineering_crs
  exact Ok.bind (fun row hr => Ok.bind (fun s hs => Ok.bind (fun d hd => Ok.bind (fun i hi =>
    Ok.pure ⟨_, row, mapError_ok hr, wears hi, hs, hd⟩))))

/-- The unit of one row: its authority, its code, its name, and a factor that is zero exactly when its cell is empty, the number of the cell otherwise. -/
def UnitOfRow (row : Array (Cell α)) (u : UnitInfo α) : Prop :=
  u.authority = (Rs.idx row 0).text ∧ u.code = (Rs.idx row 1).text ∧ u.name = (Rs.idx row 2).text ∧ u.proj_short_name = (Rs.idx row 5).text
    ∧ u.deprecated = (Rs.idx row 6).flag
    ∧ (((Rs.idx row 4).empty = true ∧ u.conv_factor = (0.0 : α)) ∨ ((Rs.idx row 4).empty = false ∧ (Rs.idx row 4).f64 = .ok u.conv_factor))

/-- The list of the units has one entry for each row of the answer, in the same order; a factor that is not a number is an error. -/
theorem n1_get_unit_list (f : AuthorityFactory α) :
    Ok (fun l => ∃ sql params rows, f.db.query sql params = .ok rows ∧ List.Forall₂ UnitOfRow rows.toList l.toList) (f.get_unit_list) := by
  unfold AuthorityFactory.get_unit_list
  extract_lets _ _ _ _ zero last
  have last_ok : ∀ u sql params, Ok (fun l : Array (UnitInfo α) => ∃ sql params rows, f.db.query sql params = .ok rows ∧ List.Forall₂ UnitOfRow rows.toList l.toList) (last u sql params) := by
    intro u sql params
    dsimp -zeta only [last]
    refine Ok.bind (fun rows hq => Ok.bind (fun l hl => Ok.pure ⟨_, _, rows, hq, ?_⟩))
    refine Ok.loop_at (P := fun i (s : Array (UnitInfo α)) => List.Forall₂ UnitOfRow (rows.toList.take i) s.toList)
      (Q := fun s => List.Forall₂ UnitOfRow rows.toList s.toList) rows _ _ List.Forall₂.nil ?_ ?_ l hl
    · intro s hs
      beta_reduce at hs
      rwa [take_all] at hs
    · intro i hi s hs
      extract_lets name per ty _ cat put
      have put_ok : ∀ u v, (((Rs.idx rows[i] 4).empty = true ∧ v = (0.0 : α)) ∨ ((Rs.idx rows[i] 4).empty = false ∧ (Rs.idx rows[i] 4).f64 = .ok v)) →
          Ok (Stays (fun s' : Array (UnitInfo α) => List.Forall₂ UnitOfRow (rows.toList.take (i + 1)) s'.toList)) (put u v) := by
        intro u v hv
        dsimp -zeta only [put]
        refine Ok.pure ⟨_, rfl, ?_⟩
        beta_reduce
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi), Array.toList_push]
        exact List.rel_append hs (List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, rfl, by simpa using hv⟩ List.Forall₂.nil)
      refine Ok.ite (fun e => put_ok () _ (Or.inl ⟨e, rfl⟩)) (fun e => Ok.bind (fun v hv => put_ok () _ (Or.inr ⟨by simpa using e, hv⟩)))
  exact Ok.ite (fun _ => last_ok () _ _) (fun _ => last_ok () _ _)

/-- The geodetic datums of a name: the datums found by that exact name, in order, and nothing else. -/
theorem n1_create_geodetic_datums_by_name (f : AuthorityFactory α) (name : String) :
    Ok (fun l => ∃ found, f.objects_from_name name #["geodetic_datum"] .Exact 0 (fun factory row => Except.map (fun datum => AuthorityObject.Datum (.Geodetic datum))
        (factory.create_geodetic_datum row.code)) = .ok found
      ∧ l.toList = found.toList.filterMap (fun o => match o with | .Datum (.Geodetic d) => some d | _ => none)) (f.create_geodetic_datums_by_name name) := by
  unfold AuthorityFactory.create_geodetic_datums_by_name
  refine Ok.bind (fun found hf => Ok.bind (fun l hl => Ok.pure ⟨found, hf, ?_⟩))
  refine LotC.array_inv_e found _ l _ (fun i s => s.toList = (found.toList.take i).filterMap (fun o => match o with | .Datum (.Geodetic d) => some d | _ => none))
    (fun s => s.toList = found.toList.filterMap (fun o => match o with | .Datum (.Geodetic d) => some d | _ => none)) rfl ?_ ?_ hl
  · intro s hs
    rwa [take_all] at hs
  · intro i hi s t hs ht
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]
    simp only [Option.toList_some, List.filterMap_append, ← hs]
    split at ht
    · rename_i d e
      cases ht
      simp [e]
    · rename_i e
      cases ht
      have : ∀ o : AuthorityObject α, (∀ d, o = .Datum (.Geodetic d) → False) →
          (match o with | .Datum (.Geodetic d) => some d | _ => none) = none := by
        intro o ho
        split
        · exact (ho _ rfl).elim
        · rfl
      simp [this _ e]

/-- The identity of a CRS in the registry: its identifier of EPSG, else its first one; for a CRS without identifier whose name is known, the first
identifier of the only object of that name and kind, and only when that object is equivalent to it. -/
theorem n1_registry_identity (crs : Crs α) (context : CoordinateOperationContext α) (x : String × String) (h : registry_identity crs context = some x) :
    (∃ i, (crs.authority_code "EPSG").or (Rs.getO crs.identifiers 0) = some i ∧ x = (Identifier.code_space' (α := α) i, Identifier.code' (α := α) i))
      ∨ ((crs.authority_code "EPSG").or (Rs.getO crs.identifiers 0) = none ∧ Rs.eqIgnoreCase crs.name "unknown" = false
        ∧ ∃ found : Crs α, (crs.is_equivalent_to_with found .Equivalent = true ∨ crs.is_equivalent_to_db found context.db = true)
          ∧ ∃ i, Rs.getO found.identifiers 0 = some i ∧ x = (Identifier.code_space' (α := α) i, Identifier.code' (α := α) i)) := by
  unfold registry_identity registry_identity.once at h
  split at h
  · rename_i i e
    cases h
    exact Or.inl ⟨i, e, rfl⟩
  rename_i e
  have e : (crs.authority_code "EPSG").or (Rs.getO crs.identifiers 0) = none := by
    cases k : (crs.authority_code "EPSG").or (Rs.getO crs.identifiers 0) with
    | none => rfl
    | some i => exact (e i k).elim
  refine Or.inr ⟨e, ?_⟩
  extract_lets name t0 authority last at h
  split at h
  · cases h
  rename_i n
  refine ⟨by simpa using n, ?_⟩
  have last_ok : ∀ u t, last u t = some x → ∃ found : Crs α, (crs.is_equivalent_to_with found .Equivalent = true ∨ crs.is_equivalent_to_db found context.db = true)
          ∧ ∃ i, Rs.getO found.identifiers 0 = some i ∧ x = (Identifier.code_space' (α := α) i, Identifier.code' (α := α) i) := by
    intro u t h
    dsimp only [last] at h
    obtain ⟨found, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h⟩ := Option.ite_none_left_eq_some.mp h
    obtain ⟨q, h⟩ := Option.ite_none_left_eq_some.mp h
    obtain ⟨i, hi, h⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, ?_, i, hi, h.symm⟩
    by_contra c
    push Not at c
    exact q c
  clear_value last
  split at h
  all_goals first
    | exact last_ok _ _ h
    | (split at h
       · cases h
       · split at h
         · exact last_ok _ _ h
         · exact last_ok _ _ h)
    | cases h

omit [Num α] in
theorem single (x : Except FactoryError (Transformation α)) :
    (Except.map (fun o => #[CoordinateOperation.Transformation o]) x).toOption.getD default = #[]
      ∨ ∃ t, (Except.map (fun o => #[CoordinateOperation.Transformation o]) x).toOption.getD default = #[.Transformation t] ∧ x = .ok t := by
  cases x with
  | error e => exact Or.inl rfl
  | ok t => exact Or.inr ⟨t, rfl, rfl⟩

/-- Between two CRSs that are not both geographic, a forced ballpark operation exists only between two geocentric CRSs, and it is one single
transformation. -/
theorem n1_forced_ballpark_operations (source target : Crs α) (h : ¬ ((geographic_of source).isSome = true ∧ (geographic_of target).isSome = true)) :
    forced_ballpark_operations source target = #[]
      ∨ ∃ a b, ∃ t : Transformation α, ∃ name, source = .Geodetic (.Geocentric a) ∧ target = .Geodetic (.Geocentric b) ∧ forced_ballpark_operations source target = #[.Transformation t]
        ∧ Transformation.create_from_code (OpProps.name' (α := α) (OpProps.new (α := α)) name) source target 1031 (Array.replicate 3 (ParameterValue.length (0.0 : α))) world_extent = .ok t := by
  generalize hf : forced_ballpark_operations source target = v
  unfold forced_ballpark_operations forced_ballpark_operations.once at hf
  split at hf
  · rename_i a b e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact (h (by simp [e1, e2])).elim
  split at hf
  · rename_i a b e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    dsimp only at hf
    generalize hx : Transformation.create_from_code (α := α) _ _ _ _ _ _ = x at hf
    rcases single x with h | ⟨t, h1, rfl⟩
    · exact Or.inl (hf.symm.trans h)
    · exact Or.inr ⟨a, b, t, _, rfl, rfl, hf.symm.trans h1, hx⟩
  · exact Or.inl hf.symm

end ProjModel.N1Rows
