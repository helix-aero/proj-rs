import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.factory.s19

/-! # `iso19111::factory`: the lists of CRSs, ellipsoids and replacements read from the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Lists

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

theorem take_next {β : Type} (a : Array β) (i : ℕ) (hi : i < a.size) : a.toList.take (i + 1) = a.toList.take i ++ [a[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]
  rfl

/-- The entry of one row: its cells, and a box that is there exactly when the cell of its west side is not empty, with the four numbers of the row. -/
def InfoOfRow (row : Array (Cell α)) (c : CrsInfo α) : Prop :=
  c.authority = (Rs.idx row 0).text ∧ c.code = (Rs.idx row 1).text ∧ c.name = (Rs.idx row 2).text ∧ c.type_name = (Rs.idx row 3).text
    ∧ c.deprecated = (Rs.idx row 4).flag ∧ c.area_name = (Rs.idx row 9).text
    ∧ (((Rs.idx row 5).empty = true ∧ c.west_lon = none ∧ c.south_lat = none ∧ c.east_lon = none ∧ c.north_lat = none)
      ∨ ((Rs.idx row 5).empty = false ∧ ∃ w s e n, (Rs.idx row 5).f64 = .ok w ∧ (Rs.idx row 6).f64 = .ok s ∧ (Rs.idx row 7).f64 = .ok e
        ∧ (Rs.idx row 8).f64 = .ok n ∧ c.west_lon = some w ∧ c.south_lat = some s ∧ c.east_lon = some e ∧ c.north_lat = some n))

/-- The list of the CRSs has one entry for each row of the answer, in the same order, and never a part of a box. -/
theorem n1_get_crs_info_list (f : AuthorityFactory α) :
    Ok (fun l : Array (CrsInfo α) => ∃ sql params rows, f.db.query sql params = .ok rows ∧ List.Forall₂ InfoOfRow rows.toList l.toList) (f.get_crs_info_list) := by
  unfold AuthorityFactory.get_crs_info_list
  refine Ok.bind (fun rows hq => Ok.bind (fun l hl => Ok.pure ⟨_, _, rows, hq, ?_⟩))
  refine Ok.loop_at (P := fun i (s : Array (CrsInfo α)) => List.Forall₂ InfoOfRow (rows.toList.take i) s.toList)
    (Q := fun s => List.Forall₂ InfoOfRow rows.toList s.toList) rows _ _ List.Forall₂.nil ?_ ?_ l hl
  · intro s hs
    beta_reduce at hs
    rwa [take_all] at hs
  · intro i hi s hs
    have add : ∀ c, InfoOfRow rows[i] c → List.Forall₂ InfoOfRow (rows.toList.take (i + 1)) (s.push c).toList := by
      intro c hc
      rw [take_next _ _ hi, Array.toList_push]
      exact List.rel_append hs (List.Forall₂.cons hc List.Forall₂.nil)
    refine Ok.ite (fun e => Ok.next (add _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨e, rfl, rfl, rfl, rfl⟩⟩)) (fun e => ?_)
    exact Ok.bind (fun w hw => Ok.bind (fun s hs => Ok.bind (fun e' he => Ok.bind (fun n hn =>
      Ok.next (add _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨by simpa using e, w, s, e', n, hw, hs, he, hn, rfl, rfl, rfl, rfl⟩⟩)))))

/-- The ellipsoids of the same size: exactly those of the rows of the answer that can be built, in order. -/
theorem n1_create_ellipsoid_from_existing (f : AuthorityFactory α) (ellipsoid : Ellipsoid α) :
    Ok (fun l : Array (Ellipsoid α) => ∃ sql params rows, f.db.query sql params = .ok rows
      ∧ l.toList = rows.toList.filterMap (fun row => ((f.child (Rs.idx row 0).text).create_ellipsoid (Rs.idx row 1).text).toOption))
      (f.create_ellipsoid_from_existing ellipsoid) := by
  unfold AuthorityFactory.create_ellipsoid_from_existing
  refine Ok.bind (fun rows hq => Ok.bind (fun l hl => Ok.pure ⟨_, _, rows, hq, ?_⟩))
  let g := fun row : Array (Cell α) => ((f.child (Rs.idx row 0).text).create_ellipsoid (Rs.idx row 1).text).toOption
  refine Ok.loop_at (P := fun i (s : Array (Ellipsoid α)) => s.toList = (rows.toList.take i).filterMap g)
    (Q := fun s => s.toList = rows.toList.filterMap g) rows _ _ rfl ?_ ?_ l hl
  · intro s hs
    rwa [take_all] at hs
  · intro i hi s hs
    cases k : (f.child (Rs.idx rows[i] 0).text).create_ellipsoid (Rs.idx rows[i] 1).text with
    | ok e =>
      have k' : g rows[i] = some e := by simp only [g, k]; rfl
      simp only [k]
      refine Ok.next ?_
      rw [take_next _ _ hi, List.filterMap_append, ← hs]
      simp [k']
    | error e =>
      have k' : g rows[i] = none := by simp only [g, k]; rfl
      simp only [k]
      refine Ok.next ?_
      rw [take_next _ _ hi, List.filterMap_append, ← hs]
      simp [k']

/-- The conversion that derives the target from the source: the one of the projected CRS of that code, and it goes from the base of this CRS to
this CRS; the source, when it is named, is the first identifier of the base. -/
theorem n1_projected_deriving_conversion (f : AuthorityFactory α) (source target : String × String) (c : Conversion α)
    (h : f.projected_deriving_conversion source target = some c) :
    ∃ p : ProjectedCRS α, (AuthorityFactory.create f.db target.1).create_projected_crs target.2 = .ok p ∧ target.1 ≠ ""
      ∧ c = { p.deriving_conversion with source := some (.Geodetic p.base_crs), target := some (.Projected p) }
      ∧ (source.1 ≠ "" → ∃ i : Identifier, Rs.getO p.base_crs.identifiers 0 = some i ∧ Identifier.code_space' (α := α) i = source.1 ∧ Identifier.code' (α := α) i = source.2) := by
  unfold AuthorityFactory.projected_deriving_conversion at h
  obtain ⟨n, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨_, h⟩ := Option.ite_none_left_eq_some.mp h
  cases h
  refine ⟨p, ?_, fun e => n (by simp [e]), rfl, fun e => ?_⟩
  · cases k : (AuthorityFactory.create f.db target.1).create_projected_crs target.2 with
    | ok q => rw [k] at hp; cases hp; rfl
    | error e => rw [k] at hp; cases hp
  · cases k : Rs.getO p.base_crs.identifiers 0 with
    | none => simp [k, e] at s
    | some i => refine ⟨i, rfl, ?_⟩; simpa [k, e] using s

/-- The replacements of a deprecated CRS: for its first identifier, one CRS for each code the registry gives, in the same order, under the authority
given; one that cannot be built is an error. A CRS without identifier has none. -/
theorem n1_non_deprecated (crs : Crs α) (db : DatabaseContext α) :
    Ok (fun l : Array (Crs α) => l = #[] ∨ ∃ table, ∃ i : Identifier, ∃ pairs, Rs.getO crs.identifiers 0 = some i
      ∧ db.non_deprecated_codes table (Identifier.code_space' (α := α) i) (Identifier.code' (α := α) i) = .ok pairs
      ∧ List.Forall₂ (fun (p : String × String) c => (AuthorityFactory.create db p.1).create_coordinate_reference_system p.2 = .ok c) pairs.toList l.toList)
      (crs.non_deprecated db) := by
  unfold Crs.non_deprecated
  extract_lets _ list0 last
  have last_ok : ∀ u table, Ok (fun l : Array (Crs α) => l = #[] ∨ ∃ table, ∃ i : Identifier, ∃ pairs, Rs.getO crs.identifiers 0 = some i
      ∧ db.non_deprecated_codes table (Identifier.code_space' (α := α) i) (Identifier.code' (α := α) i) = .ok pairs
      ∧ List.Forall₂ (fun (p : String × String) c => (AuthorityFactory.create db p.1).create_coordinate_reference_system p.2 = .ok c) pairs.toList l.toList)
      (last u table) := by
    intro u table
    dsimp -zeta only [last]
    split
    · rename_i i hi
      refine Ok.bind (fun pairs hp => Ok.bind (fun l hl => Ok.pure (Or.inr ⟨_, i, pairs, hi, hp, ?_⟩)))
      let R := fun (p : String × String) (c : Crs α) => (AuthorityFactory.create db p.1).create_coordinate_reference_system p.2 = .ok c
      refine Ok.loop_at (P := fun i (s : Array (Crs α)) => List.Forall₂ R (pairs.toList.take i) s.toList)
        (Q := fun s => List.Forall₂ R pairs.toList s.toList) pairs _ _ List.Forall₂.nil ?_ ?_ l hl
      · intro s hs
        rwa [take_all] at hs
      · intro k hk s hs
        refine Ok.bind (fun c hc => Ok.next ?_)
        rw [take_next _ _ hk, Array.toList_push]
        exact List.rel_append hs (List.Forall₂.cons hc List.Forall₂.nil)
    · exact Ok.pure (Or.inl rfl)
  clear_value last
  split <;> first
    | exact last_ok _ _
    | exact Ok.pure (Or.inl rfl)

end ProjModel.N1Lists
