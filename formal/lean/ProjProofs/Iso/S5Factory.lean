import ProjProofs.Iso.N1Filter
import ProjModel.Gen.proj.s16

/-! # The entries that ask the registry: a projected CRS by its code, the operations of a builder -/

namespace ProjModel.S5Factory

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem s5_orE {ε β : Type} (x y z : Except ε β) (hv : ∀ v, x = .ok v → z = .ok v) (he : ∀ e, x = .error e → z = Rs.orE y (.error e)) :
    (∀ v, z = .ok v ↔ x = .ok v ∨ (∃ e, x = .error e) ∧ y = .ok v) ∧ ∀ e, z = .error e ↔ x = .error e ∧ ∃ e', y = .error e' := by
  cases x with
  | ok v => rw [hv v rfl]; simp
  | error e => rw [he e rfl]; cases y <;> simp [Rs.orE]

/-- A projected CRS is the one written in the columns of the registry; when these give none, the one of the definition written as a text, and only then.
It is refused exactly when both refuse, with the error of the columns. The definition is read by `projected_from_text`, which adds nothing to it. -/
theorem s5_create_projected_crs (f : AuthorityFactory α) (code : String) :
    let parts := (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part1
    let columns := parts.iso19111_factory_AuthorityFactory_create_projected_crs_from_columns f code
    let text := parts.iso19111_factory_AuthorityFactory_projected_from_text f code
    (∀ c, f.create_projected_crs code = .ok c ↔ columns = .ok c ∨ (∃ e, columns = .error e) ∧ text = .ok c)
      ∧ (∀ e, f.create_projected_crs code = .error e ↔ columns = .error e ∧ ∃ e', text = .error e')
      ∧ f.projected_from_text code = parts.iso19111_factory_AuthorityFactory_projected_crs_from_definition f code := by
  intro parts columns text
  have h := s5_orE columns text (f.create_projected_crs code)
    (fun v h => by
      unfold AuthorityFactory.create_projected_crs AuthorityFactory.create_projected_crs.once
      rw [show (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs_from_columns f code = _ from h])
    (fun e h => by
      unfold AuthorityFactory.create_projected_crs AuthorityFactory.create_projected_crs.once
      rw [show (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs_from_columns f code = _ from h])
  exact ⟨h.1, h.2, rfl⟩

/-- What a builder gives between two CRSs is the answer of the factory of operations, error or not, whatever the builder: and each operation keeps the
accuracy and the choice about ballpark steps of the context. -/
theorem s5_builder_operations (b : Gen.proj.ProjBuilder α) (source target : Crs α) (context : CoordinateOperationContext α) :
    b.create_operations source target context = (CoordinateOperationFactory.create (α := α)).create_operations source target context
      ∧ ∀ l, b.create_operations source target context = .ok l → ∀ o ∈ l, N1Filter.Promised context o :=
  ⟨rfl, fun l h => N1Filter.n1_create_operations _ source target context l h⟩

end ProjModel.S5Factory
