import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.factory.s19

/-! # The base of a CRS, as it is searched in the registry -/

set_option linter.unusedSectionVars false

namespace ProjModel.U8Identify

open ProjModel LotC Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem u8_deep (n : ℕ) (crs : Crs α) (factory : Option (AuthorityFactory α)) :
    (AuthorityFactory.create_compound_crs_from_existing.deep (α := α) (n + 1) ()).iso19111_model_Crs_identify_with crs factory =
      Crs.identify_with.once (α := α) (AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) crs factory := by
  rw [AuthorityFactory.create_compound_crs_from_existing.deep]

/-- A geographic base has longitude then latitude. -/
def u8_east_north (crs : GeographicCRS α) : Prop :=
  crs.coordinate_system.axes.size = 2 ∧ (Rs.idx crs.coordinate_system.axes 0).direction = "east" ∧
    (Rs.idx crs.coordinate_system.axes 1).direction = "north"

/-- What is searched for a base, for every base, any registry and none. A geographic base with exactly two axes, east then north, is searched as the
same CRS turned round: latitude then longitude in the unit of its first axis, on its own datum or ensemble and under its own name, but without its
identifiers. Every other base, geographic or not, is searched as it is. -/
theorem u8_identify_base (base : GeodeticCRS α) (factory : Option (AuthorityFactory α)) :
    (∀ crs, base = .Geographic crs → u8_east_north crs → identify.identify_base base factory = GeodeticCRS.identify_with (.Geographic
      { identified := .named (α := α) (crs.name (α := α)), datum := crs.datum, ensemble := crs.ensemble,
        coordinate_system := .create_latitude_longitude (Rs.idx crs.coordinate_system.axes 0).unit, implicit_cs := false }) factory) ∧
    ((∀ crs, base = .Geographic crs → ¬ u8_east_north crs) → identify.identify_base base factory = base.identify_with factory) := by
  have e := fun c => u8_deep 999999 (α := α) c factory
  change ∀ c, (AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel ()).iso19111_model_Crs_identify_with c factory = _ at e
  have turned : ∀ crs : GeographicCRS α, u8_east_north crs ↔ (((Int.ofNat crs.coordinate_system.axes.size) = (2 : ℤ)) ∧
      (Rs.idx crs.coordinate_system.axes 0).direction = "east") ∧ (Rs.idx crs.coordinate_system.axes 1).direction = "north" := by
    intro crs
    unfold u8_east_north
    rw [and_assoc]
    refine and_congr_left fun _ => ?_
    simp only [Int.ofNat_eq_natCast]; omega
  unfold identify.identify_base identify.identify_base.once
  simp only [e]
  constructor
  · rintro crs rfl h
    have : identify.latitude_longitude_base crs = some ⟨.named (α := α) (crs.name (α := α)), crs.datum, crs.ensemble,
        .create_latitude_longitude (Rs.idx crs.coordinate_system.axes 0).unit, false⟩ := by
      unfold identify.latitude_longitude_base
      exact ite_eq_left ((turned crs).1 h)
    dsimp only
    rw [this]; rfl
  · intro h
    cases base with
    | Geographic crs =>
      have : identify.latitude_longitude_base crs = none := by
        unfold identify.latitude_longitude_base
        exact ite_eq_right fun k => h crs rfl ((turned crs).2 k)
      dsimp only
      rw [this]; rfl
    | Geocentric crs => rfl
    | Spherical crs => rfl

end ProjModel.U8Identify
