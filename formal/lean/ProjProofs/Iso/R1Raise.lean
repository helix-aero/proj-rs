import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: a CRS given a height -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R1Raise

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

/-- A geographic CRS with a height: the same one when it has not two axes, else a CRS of which it is the two dimensional part, or itself with one more axis. -/
def R1Raised (g g' : GeographicCRS α) : Prop :=
  (g.coordinate_system.axes.size ≠ 2 ∧ g' = g)
    ∨ (g.coordinate_system.axes.size = 2 ∧ (g.is_2d_part_of_3d g' = true
      ∨ g' = { g.promote_to_3d with identified := identify.promoted_properties (α := α) g.identified }))

private theorem r1raise (r : Unit → Gen.crs.ignf_definition.Cycle α) (g : GeographicCRS α) (db : DatabaseContext α) :
    R1Raised g (GeographicCRS.promote_to_3d_with_db.once r g (some db)) := by
  unfold GeographicCRS.promote_to_3d_with_db.once
  by_cases two : (Int.ofNat g.coordinate_system.axes.size) ≠ (2 : Int)
  · rw [ite_eq_left two]
    exact Or.inl ⟨fun h => two (by rw [h]; rfl), rfl⟩
  rw [ite_eq_right two]
  have two : g.coordinate_system.axes.size = 2 := Int.ofNat.inj (not_not.mp two)
  refine Or.inr ⟨two, ?_⟩
  dsimp only
  split
  · split
    · split
      · rename_i both
        exact Or.inl both.2
      · exact Or.inr rfl
    · exact Or.inr rfl
  · exact Or.inr rfl

/-- Giving a height to a CRS keeps its kind and changes nothing else than a geographic CRS of two axes, held alone or as a geodetic CRS: that one becomes a CRS
of the registry whose two dimensional part it is, or itself with one more axis. A projected, vertical, compound, geocentric or bound CRS, and a
geographic CRS that has its height already, come back as they are. -/
theorem r1_promote_crs_to_3d (crs : Crs α) (db : DatabaseContext α) :
    (∀ g, crs = .Geographic g → ∃ g', promote_crs_to_3d crs db = .Geographic g' ∧ R1Raised g g')
      ∧ (∀ g, crs = .Geodetic (.Geographic g) → ∃ g', promote_crs_to_3d crs db = .Geodetic (.Geographic g') ∧ R1Raised g g')
      ∧ ((∀ g, crs ≠ .Geographic g ∧ crs ≠ .Geodetic (.Geographic g)) → promote_crs_to_3d crs db = crs) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rintro g rfl
    exact ⟨_, rfl, r1raise (Gen.crs.ignf_definition.deep 999999) g db⟩
  · rintro g rfl
    exact ⟨_, rfl, r1raise (Gen.crs.ignf_definition.deep 999999) g db⟩
  · unfold promote_crs_to_3d promote_crs_to_3d.once
    split
    · exact absurd rfl (h _).1
    · exact absurd rfl (h _).2
    · rfl

end ProjModel.R1Raise
