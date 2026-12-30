import ProjModel.Gen.iso19111.model.s06
import Mathlib.Tactic

/-! # The PROJ string of a CRS, with and without a database -/

set_option linter.unusedVariables false

namespace ProjModel.S6Exports

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.bound_export

variable {α : Type} [Num α]

/-- A CRS that is neither bound nor compound. -/
def s6_Single : Crs α → Prop
  | .Bound _ => False
  | .Compound _ => False
  | _ => True

/-- What the export asks of the functions of its recursive group: nothing for a single CRS. -/
private theorem s6_single_once (r r' : Unit → export_bound.Cycle α) (c : Crs α) (h : s6_Single c) (e : projstring.ProjExtras α) :
    Crs.export_with.once r c e = Crs.export_with.once r' c e := by
  cases c <;> first | rfl | exact h.elim

private theorem s6_deep_single (n m : Nat) (c : Crs α) (h : s6_Single c) (e : projstring.ProjExtras α) :
    (export_bound.deep (α := α) (n + 1) ()).iso19111_model_Crs_export_with c e
      = (export_bound.deep (α := α) (m + 1) ()).iso19111_model_Crs_export_with c e :=
  s6_single_once _ _ c h e

private theorem s6_fuel : Rs.loopFuel = 999998 + 1 + 1 := rfl

/-- Each kind of CRS is written by its own writer. The engineering, derived projected, temporal and parametric ones never have a PROJ
string, a geographic and a vertical one always have. -/
theorem s6_export_with (e : projstring.ProjExtras α) :
    (∀ g, (Crs.Geographic g).export_with e = .ok (projstring.geographic_proj g e)) ∧
      (∀ g, (Crs.Geodetic g).export_with e = g.export_with e) ∧
      (∀ p, (Crs.Projected p).export_with e = p.export_with e) ∧
      (∀ v, (Crs.Vertical v).export_with e = .ok (projstring.vertical_proj v e)) ∧
      (∀ d, (Crs.Derived d).export_with e = projstring.derived_geographic_proj d e) ∧
      ∀ c : Crs α, ((∃ x, c = .Engineering x) ∨ (∃ x, c = .DerivedProjected x) ∨ (∃ x, c = .Temporal x) ∨ ∃ x, c = .Parametric x) →
        c.export_with e = .error (.Format "this CRS kind has no PROJ string export") := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro c (⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩) <;> rfl

private theorem s6_bound_once (r r' : Unit → export_bound.Cycle α)
    (b : BoundCRS α) (g : Option (GeographicCRS α)) (db : Option (factory.DatabaseContext α))
    (h : ∀ e, (r ()).iso19111_model_Crs_export_with b.source_crs e = (r' ()).iso19111_model_Crs_export_with b.source_crs e) :
    export_bound.once r b g db = export_bound.once r' b g db := by
  unfold export_bound.once
  simp only [h]

/-- A bound CRS over a single one is written by `export_bound`, without a database and whatever the extras; so it is as well with a
database that is asked for the grid names. -/
theorem s6_export_bound (b : BoundCRS α) (h : s6_Single b.source_crs) (e : projstring.ProjExtras α) (db : factory.DatabaseContext α) :
    (Crs.Bound b).export_with e = export_bound b none none ∧ (Crs.Bound b).export_to_proj_string = export_bound b none none ∧
      (Crs.Bound b).export_to_proj_string_with_database db = export_bound b none (some db) := by
  refine ⟨?_, ?_, rfl⟩
  · change export_bound.once (export_bound.deep 999999) b none none = export_bound.once (export_bound.deep Rs.loopFuel) b none none
    rw [s6_fuel]
    exact s6_bound_once _ _ _ _ _ fun e => s6_deep_single _ _ _ h e
  · change export_bound.once (export_bound.deep 999998) b none none = export_bound.once (export_bound.deep Rs.loopFuel) b none none
    rw [s6_fuel]
    exact s6_bound_once _ _ _ _ _ fun e => s6_deep_single 999997 _ _ h e

private theorem s6_ok_bind {ε β γ : Type} (a : β) (f : β → Except ε γ) : ((Except.ok a : Except ε β) >>= f) = f a := rfl

private theorem s6_bound_names (r : Unit → export_bound.Cycle α) (b : BoundCRS α) (db : factory.DatabaseContext α) :
    (select.proj_grid_names b.transformation' db = .ok #[] → export_bound.once r b none (some db) = export_bound.once r b none none) ∧
      ∀ x, select.proj_grid_names b.transformation' db = .error x → export_bound.once r b none (some db) = .error x := by
  refine ⟨fun k => ?_, fun x k => ?_⟩
  · unfold export_bound.once
    simp only [k, s6_ok_bind, List.map_toArray, List.map_nil]
  · unfold export_bound.once
    simp only [k]
    rfl

/-- The names of the grids are all that the database gives to a bound CRS: no name to change, and the text is the one without a database;
an error in the search of the names is the error of the export. -/
theorem s6_export_bound_database (b : BoundCRS α) (h : s6_Single b.source_crs) (db : factory.DatabaseContext α) :
    (select.proj_grid_names b.transformation' db = .ok #[] →
        (Crs.Bound b).export_to_proj_string_with_database db = (Crs.Bound b).export_to_proj_string) ∧
      ∀ x, select.proj_grid_names b.transformation' db = .error x →
        (Crs.Bound b).export_to_proj_string_with_database db = .error x := by
  have e := s6_export_bound b h default db
  rw [e.2.1, e.2.2]
  exact s6_bound_names (export_bound.deep Rs.loopFuel) b db

/-- A single CRS has one PROJ string: with a database or without, and as a projected CRS or as a CRS, it is that of `export_with`
without any shift, and no database is asked. -/
theorem s6_export_single (c : Crs α) (h : s6_Single c) (db : factory.DatabaseContext α) (p : ProjectedCRS α) :
    c.export_to_proj_string = c.export_with default ∧ c.export_to_proj_string_with_database db = c.export_to_proj_string ∧
      p.export_to_proj_string = (Crs.Projected p).export_to_proj_string := by
  have down : ∀ (c : Crs α) (h : s6_Single c), c.export_to_proj_string = c.export_with default := by
    intro c h
    have step : ∀ n r, Crs.export_to_proj_string.once (export_bound.deep (α := α) (n + 1)) c = Crs.export_with.once r c default :=
      fun n r => s6_single_once _ _ c h _
    exact step 999999 _
  refine ⟨down c h, ?_, (down (.Projected p) trivial).symm ▸ (s6_export_with default).2.2.1 p |>.symm⟩
  · cases c <;> first | exact h.elim | rfl

/-- A component that is single, or bound over a single one. -/
def s6_Component : Crs α → Prop
  | .Bound b => s6_Single b.source_crs
  | c => s6_Single c

private theorem s6_loop {ι σ ε : Type} (l : List ι) (f g : ι → σ → Except ε (ForInStep σ)) (h : ∀ i ∈ l, ∀ s, f i s = g i s) (s : σ) :
    forIn l s f = forIn l s g := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.forIn_cons, List.forIn_cons, h i List.mem_cons_self s]
    congr 1
    funext r
    cases r with
    | done b => rfl
    | yield b => exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) b

private theorem s6_compound_once (r r' : Unit → export_bound.Cycle α) (c : CompoundCRS α) (db : Option (factory.DatabaseContext α))
    (hb : ∀ b : BoundCRS α, Crs.Bound b ∈ c.components' → ∀ g,
      (r ()).iso19111_bound_export_export_bound b g db = (r' ()).iso19111_bound_export_export_bound b g db)
    (hs : ∀ x ∈ c.components', s6_Single x →
      (r ()).iso19111_model_Crs_export_to_proj_string x = (r' ()).iso19111_model_Crs_export_to_proj_string x)
    (hc : ∀ x ∈ c.components', s6_Component x) :
    export_compound.once r c db = export_compound.once r' c db := by
  unfold export_compound.once
  dsimp only
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  congr 1
  refine s6_loop _ _ _ (fun x hx s => ?_) _
  have hm := Array.mem_toList_iff.1 hx
  cases x with
  | Bound b => simp only [hb b hm]
  | _ => simp only [hs _ hm (hc _ hm)]

/-- A compound CRS whose components are single, or bound over a single one, is written by `export_compound`: without a database and
whatever the extras, or with the database asked for the grid names. -/
theorem s6_export_compound (c : CompoundCRS α) (hc : ∀ x ∈ c.components', s6_Component x) (e : projstring.ProjExtras α)
    (db : factory.DatabaseContext α) :
    (Crs.Compound c).export_with e = export_compound c none ∧ (Crs.Compound c).export_to_proj_string = export_compound c none ∧
      (Crs.Compound c).export_to_proj_string_with_database db = export_compound c (some db) := by
  have key : ∀ n, export_compound.once (export_bound.deep (α := α) (n + 3)) c none
      = export_compound.once (export_bound.deep (α := α) Rs.loopFuel) c none := by
    intro n
    refine s6_compound_once _ _ _ _ (fun b hb g => ?_) (fun x _ hs => ?_) hc
    · have go : ∀ k, (export_bound.deep (α := α) (n + 3) ()).iso19111_bound_export_export_bound b g none
          = (export_bound.deep (α := α) (k + 3) ()).iso19111_bound_export_export_bound b g none := fun k =>
        s6_bound_once (export_bound.deep (n + 2)) (export_bound.deep (k + 2)) b g none
          fun e => s6_deep_single (n + 1) (k + 1) _ (hc _ hb) e
      exact go 999997
    · have go : ∀ k, (export_bound.deep (α := α) (n + 3) ()).iso19111_model_Crs_export_to_proj_string x
          = (export_bound.deep (α := α) (k + 3) ()).iso19111_model_Crs_export_to_proj_string x := fun k =>
        s6_deep_single (n + 1) (k + 1) x hs default
      exact go 999997
  exact ⟨key 999996, key 999995, rfl⟩

end ProjModel.S6Exports
