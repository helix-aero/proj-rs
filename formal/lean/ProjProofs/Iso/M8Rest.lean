import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # The other direction, one operation alone, heights that are not in metres -/

namespace ProjModel.M8Rest

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

/-- Geographic to geocentric with another datum: the operations found the other way round, each inverted, in the same order. -/
theorem m8_geographic_geocentric_reverse (r : Unit → Gen.crs.ignf_definition.Cycle α) (s t : Crs α) (rule : geodetic_ops.BallparkRule)
    (h : geodetic_ops.is_geocentric s = false) :
    geodetic_ops.geographic_geocentric_different_datum.once r s t rule
      = ((r ()).part1.iso19111_geodetic_ops_geographic_geocentric_different_datum t s rule).map
          (fun l => l.map CoordinateOperation.inverse) := by
  unfold geodetic_ops.geographic_geocentric_different_datum.once
  rw [ite_eq_left (by rw [h]; decide)]
  generalize (r ()).part1.iso19111_geodetic_ops_geographic_geocentric_different_datum t s rule = q
  cases q <;> rfl

/-- `compute_metadata_unchecked` of one operation is this operation. -/
theorem m8_metadata_one (o : CoordinateOperation α) : compound.compute_metadata_unchecked #[o] = o := by
  unfold compound.compute_metadata_unchecked
  have e (n : ℕ) : ((Gen.crs.ignf_definition.deep (α := α) (n + 1)) ()).part0.iso19111_compound_chain
      = compound.chain.once (Gen.crs.ignf_definition.deep (α := α) n) := rfl
  rw [show Rs.loopFuel = 999999 + 1 from rfl]
  generalize 999999 = n
  unfold compound.compute_metadata_unchecked.once
  simp only [e]
  generalize Gen.crs.ignf_definition.deep (α := α) n = r
  rfl

/-- `promote_to_3d_as` leaves a vertical and a compound CRS alone. -/
theorem m8_promote_as (v : VerticalCRS α) (c : CompoundCRS α) (n : String) (db : Option (factory.DatabaseContext α)) (a : Axis α) :
    Crs.promote_to_3d_as (.Vertical v) n db a = .Vertical v ∧ Crs.promote_to_3d_as (.Compound c) n db a = .Compound c := by
  unfold Crs.promote_to_3d_as
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  exact ⟨rfl, rfl⟩

/-- `geoid_vertical_non_metre_geographic` starts from the operations in metres: without any, no candidate. -/
theorem m8_geoid_non_metre (r : Unit → Gen.crs.ignf_definition.Cycle α) (v : VerticalCRS α) (g : GeographicCRS α)
    (x : factory.CoordinateOperationContext α)
    (h : ∀ c, (r ()).part0.iso19111_compound_geoid_vertical (.Vertical v) c x = .ok #[]) :
    compound.geoid_vertical_non_metre_geographic.once r v g x = .ok #[] := by
  unfold compound.geoid_vertical_non_metre_geographic.once
  simp only [h]; rfl

/-- `geocentric_translation` between two CRS of one datum has accuracy 0. -/
theorem m8_geocentric_translation (s t : Crs α) (rule : geodetic_ops.BallparkRule) (o : Transformation α)
    (h : geodetic_ops.geocentric_translation s t rule = .ok o) (k : geodetic_ops.BallparkRule.same_datum (α := α) rule = true) :
    o.accuracy = some 0.0 := by
  unfold geodetic_ops.geocentric_translation at h
  simp only [k, ite_true] at h
  generalize Transformation.create_from_code (α := α) _ _ _ _ _ _ = q at h
  cases q <;> cases h
  rfl

end ProjModel.M8Rest
