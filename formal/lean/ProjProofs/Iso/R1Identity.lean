import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the code under which the registry knows a CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R1Identity

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

/-- The identity that a search under the name of a CRS gives to it. -/
def R1Found (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (context : CoordinateOperationContext α) (id : String × String) : Prop :=
  ∃ kind ∈ [ObjectType.Geographic2dCrs, .Geographic3dCrs, .ProjectedCrs, .VerticalCrs], ∃ objects found i,
    (r ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name
        (AuthorityFactory.create context.db (if context.authority = "any" then "" else context.authority)) crs.name #[kind] .Exact 2 = .ok objects
      ∧ objects.size = 1 ∧ Rs.idx objects 0 = .Crs found
      ∧ (crs.is_equivalent_to_with found .Equivalent = true ∨ crs.is_equivalent_to_db found context.db = true)
      ∧ found.identifiers[0]? = some i ∧ id = (i.code_space' (α := α), i.code' (α := α))

/-- The code under which a search knows a CRS: its own, the one of EPSG first. A CRS without an identifier only gets the code of the CRS of the registry with
exactly its name, when there is one and no other, of the same kind and equivalent to it; a CRS named `unknown` gets none. -/
theorem r1_registry_identity (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (context : CoordinateOperationContext α) (id : String × String)
    (h : registry_identity.once r crs context = some id) :
    (∃ i, (crs.authority_code "EPSG").or (Rs.getO crs.identifiers 0) = some i ∧ id = (i.code_space' (α := α), i.code' (α := α)))
      ∨ ((crs.authority_code "EPSG").or (Rs.getO crs.identifiers 0) = none ∧ ¬ Rs.eqIgnoreCase crs.name "unknown" = true ∧ R1Found r crs context id) := by
  unfold registry_identity.once at h
  cases he : (crs.authority_code "EPSG").or (Rs.getO crs.identifiers 0) with
  | some i =>
    rw [he] at h
    cases h
    exact Or.inl ⟨i, rfl, rfl⟩
  | none =>
    rw [he] at h
    refine Or.inr ⟨rfl, ?_⟩
    dsimp only at h
    by_cases u : Rs.eqIgnoreCase crs.name "unknown" = true
    · rw [ite_eq_left u] at h; cases h
    rw [ite_eq_right u] at h
    refine ⟨u, ?_⟩
    have tail : ∀ kind ∈ [ObjectType.Geographic2dCrs, .Geographic3dCrs, .ProjectedCrs, .VerticalCrs],
        ((((r ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name
          (AuthorityFactory.create context.db (if context.authority = "any" then "" else context.authority)) crs.name #[kind] .Exact 2).toOption).bind fun objects =>
          if ¬ ((objects.size = 1) ∧ ((match Rs.idx objects 0 with | AuthorityObject.Crs found => true | _ => false) = true)) then none
          else
            let found := (match Rs.idx objects 0 with | AuthorityObject.Crs found => found | _ => default : Crs α)
            if (¬ (crs.is_equivalent_to_with found .Equivalent = true)) ∧ (¬ (crs.is_equivalent_to_db found context.db = true)) then none
            else (Rs.getO found.identifiers 0).map fun i => (i.code_space' (α := α), i.code' (α := α))) = some id → R1Found r crs context id := by
      intro kind hk h
      obtain ⟨objects, ho, h⟩ := Option.bind_eq_some_iff.mp h
      have ho : (r ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name
          (AuthorityFactory.create context.db (if context.authority = "any" then "" else context.authority)) crs.name #[kind] .Exact 2 = .ok objects := by
        revert ho
        generalize (r ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name _ _ _ _ _ = x
        cases x <;> intro ho <;> cases ho
        rfl
      cases hx : Rs.idx objects 0 with
      | Crs found =>
        rw [hx] at h
        dsimp only at h
        by_cases one : objects.size = 1
        swap
        · rw [ite_eq_left (by simp [one])] at h; cases h
        rw [ite_eq_right (by simp [one])] at h
        by_cases eq : (¬ (crs.is_equivalent_to_with found .Equivalent = true)) ∧ (¬ (crs.is_equivalent_to_db found context.db = true))
        · rw [ite_eq_left eq] at h; cases h
        rw [ite_eq_right eq] at h
        obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.mp h
        exact ⟨kind, hk, objects, found, i, ho, one, hx, by by_contra n; exact eq ⟨fun a => n (Or.inl a), fun a => n (Or.inr a)⟩, hi, e.symm⟩
      | _ =>
        rw [hx] at h
        dsimp only at h
        rw [ite_eq_left (by simp)] at h
        cases h
    split at h
    · split at h
      · cases h
      · split at h
        · exact tail _ (by simp) h
        · exact tail _ (by simp) h
    · split at h
      · cases h
      · split at h
        · exact tail _ (by simp) h
        · exact tail _ (by simp) h
    · exact tail _ (by simp) h
    · exact tail _ (by simp) h
    · cases h

end ProjModel.R1Identity
