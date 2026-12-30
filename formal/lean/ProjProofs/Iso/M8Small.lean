import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.crs_ops.s02
import ProjModel.Gen.iso19111.identify.s06
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s08

/-! # Small functions: routes through a third CRS, geodetic pairs, grids -/

namespace ProjModel.M8Small

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

/-- `through_crs`: when there is no way from the source to the intermediate CRS, and the search from there to the target does
not fail, the list given comes back unchanged. -/
theorem m8_through_crs (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : factory.CoordinateOperationFactory) (s t i : Crs α)
    (x : factory.CoordinateOperationContext α) (l m : Array (CoordinateOperation α))
    (h : (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f s i x = .ok #[])
    (k : (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f i t x = .ok m) :
    compound.through_crs.once r f s t i x l = .ok l := by
  unfold compound.through_crs.once
  rw [h, k]; rfl

/-- `geodetic_operations`: two CRS that are neither geographic nor geocentric have no candidate; a geocentric and a geographic CRS
of one datum have, when it can be built, exactly one operation, a conversion from the first to the second. -/
theorem m8_geodetic_operations (s t : Crs α) (rule : geodetic_ops.BallparkRule) :
    (factory.geographic_of s = none → geodetic_ops.is_geocentric s = false → geodetic_ops.geodetic_operations s t rule = .ok #[])
      ∧ (∀ (g : GeographicCRS α) (l : Array (CoordinateOperation α)), factory.geographic_of s = none → geodetic_ops.is_geocentric s = true → factory.geographic_of t = some g →
          geodetic_ops.is_geocentric t = false → geodetic_ops.BallparkRule.same_datum (α := α) rule = true → geodetic_ops.geodetic_operations s t rule = .ok l →
          ∃ c, l = #[.Conversion c] ∧ c.source = some s ∧ c.target = some t) := by
  unfold geodetic_ops.geodetic_operations
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold geodetic_ops.geodetic_operations.once
  constructor
  · intro h k
    simp only [h, k]
    cases geodetic_ops.is_geocentric t <;> cases factory.geographic_of t <;> rfl
  · intro g l h k h' k' q e
    simp only [h, k, h', k', q, Option.isSome, true_or, ite_true] at e
    unfold geodetic_ops.geographic_geocentric_conversion Conversion.create_geographic_geocentric at e
    generalize Conversion.from_code (α := α) _ 9602 #[] = q at e
    cases q with
    | error e' => cases e
    | ok c => cases e; exact ⟨_, rfl, rfl, rfl⟩

/-- `effective_operation`: the operation of a forward step, the inverse of the one of a reversed step. -/
theorem m8_effective_operation (s : ConcatenatedStep α) :
    (s.reverse = false → identify.effective_operation s = s.operation)
      ∧ (s.reverse = true → identify.effective_operation s = s.operation.inverse) := by
  obtain ⟨o, b⟩ := s
  constructor <;> (intro h; cases h; rfl)

/-- `geodetic_equivalent_with_database`: the database only matters between two geographic CRS. -/
theorem m8_geodetic_equivalent (l r : GeodeticCRS α) (c : equiv.Equivalence) (a b : factory.DatabaseContext α)
    (h : ∀ g, l ≠ .Geographic g) :
    identify.geodetic_equivalent_with_database l r c a = identify.geodetic_equivalent_with_database l r c b
      ∧ identify.geodetic_equivalent_with_database l r c a = l.is_equivalent_to_with r c := by
  cases l with
  | Geographic g => exact absurd rfl (h g)
  | _ => exact ⟨rfl, rfl⟩

/-- An optional grid, with its leading `@`, never stops an operation. -/
theorem m8_grid_serves (g : String) (h : Rs.startsWith g (Rs.pChar '@') = true) : select.grid_serves (α := α) g = true := by
  unfold select.grid_serves
  rw [h, Bool.or_true]

/-- The default request: a warning when the best operation cannot be used, any authority, no epoch. -/
theorem m8_default_options :
    (select.FacadeRequest.default_options : select.FacadeRequest α).policy = .Warn
      ∧ (select.FacadeRequest.default_options : select.FacadeRequest α).authority = ""
      ∧ (select.FacadeRequest.default_options : select.FacadeRequest α).epochs = (none, none) := ⟨rfl, rfl, rfl⟩

/-- `anchor_of_geodetic` gives the datum and the ensemble of the CRS, in this order. -/
theorem m8_anchor (c : GeodeticCRS α) :
    (crs_ops.anchor_of_geodetic c).1 = c.datum ∧ (crs_ops.anchor_of_geodetic c).2 = c.datum_ensemble := ⟨rfl, rfl⟩

/-- `model_operations`: a geoid model without identifier, whose name does not begin with `PROJ `, is looked for by its name in
the registry. -/
theorem m8_model_operations (r : Unit → Gen.crs.ignf_definition.Cycle α) (v : VerticalCRS α) (g : GeographicCRS α) (m : GeoidModel α)
    (x : factory.CoordinateOperationContext α) (h : m.identifiers = #[]) (k : Rs.stripPrefix m.name' (Rs.pStr "PROJ ") = none) :
    compound.model_operations.once r v g m x = (r ()).part1.iso19111_factory_geoid_model_operations x m.name' := by
  unfold compound.model_operations.once
  rw [h, k]
  have e : Rs.getO (#[] : Array Identifier) 0 = none := by simp [Rs.getO]
  rw [e]
  generalize (r ()).part1.iso19111_factory_geoid_model_operations x m.name' = q
  cases q <;> rfl

/-- `interpolation_legs`: no operation of the second leg is a shift of a GeoTIFF grid. -/
theorem m8_interpolation_legs (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : factory.CoordinateOperationFactory) (s t : Crs α)
    (i g : GeographicCRS α) (x : factory.CoordinateOperationContext α) (a b : Array (CoordinateOperation α))
    (h : compound.interpolation_legs.once r f s t i g x = .ok (a, b)) : ∀ o ∈ b, compound.is_gtiff_shift o x = false := by
  unfold compound.interpolation_legs.once at h
  simp only [] at h
  generalize (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f s (Crs.Geographic i) x = p at h
  generalize (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f _ t x = q at h
  cases p with
  | error e => cases h
  | ok p =>
    cases q with
    | error e => cases h
    | ok q =>
      cases h
      intro o ho
      simpa using (Array.mem_filter.mp ho).2

end ProjModel.M8Small
