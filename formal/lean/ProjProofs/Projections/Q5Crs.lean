import ProjProofs.Reals
import ProjModel.Gen.projections.models.defmodel_grids.s03
import ProjModel.Gen.projections.gridshift.s00

/-! # Which CRS of a deformation model are in degrees, and the number of a band -/

namespace ProjModel.Gen.projections.Q5Crs

open ProjModel ProjModel.Gen.projections

set_option linter.deprecated false

variable {α : Type} [Num α]

/-- **A CRS of a deformation model is taken for a projected one exactly when** its name is an authority and a code, with a colon between them, and
the base has a projected CRS under them; any other name, or a base that does not serve, gives a geographic one. -/
theorem q5_is_geographic_crs (self : models.defmodel_grids.ShiftGridProvider) (definition : String) :
    models.defmodel_grids.ShiftGridProvider.is_geographic_crs (α := α) self definition = false ↔
      ∃ auth code, Rs.splitOnce definition (Rs.pChar ':') = some (auth, code) ∧
        (outside.Connection.query_row (α := α) (outside.embedded (α := α)) "SELECT 1 FROM projected_crs WHERE auth_name = ?1 AND code = ?2"
          #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] (fun _ => .ok ()) : Except outside.SqlError Unit) = .ok () := by
  unfold models.defmodel_grids.ShiftGridProvider.is_geographic_crs models.defmodel.is_geographic projdb.with_db
  cases h : Rs.splitOnce definition (Rs.pChar ':') with
  | none => simp [Id.run, pure]
  | some p =>
    obtain ⟨a, c⟩ := p
    dsimp only
    cases k : (outside.Connection.query_row (α := α) (outside.embedded (α := α)) "SELECT 1 FROM projected_crs WHERE auth_name = ?1 AND code = ?2"
          #[.Text (Rs.bytes a), .Text (Rs.bytes c)] (fun _ => .ok ()) : Except outside.SqlError Unit) with
    | error e =>
      constructor
      · intro n; cases n
      · rintro ⟨a', c', e1, e2⟩; cases e1; rw [k] at e2; cases e2
    | ok u => exact ⟨fun _ => ⟨a, c, rfl, k⟩, fun _ => rfl⟩

/-- **The number of a band on 32 bits** is unchanged when it fits; one that does not is the first band, not a negative one. -/
theorem q5_i32_band (band : Int) (h : 0 ≤ band) :
    0 ≤ gridshift.i32_band (α := α) band ∧ gridshift.i32_band (α := α) band ≤ band ∧
      (gridshift.i32_band (α := α) band = band ↔ band ≤ 2 ^ 31 - 1) := by
  unfold gridshift.i32_band
  by_cases c : band ≤ 2 ^ 31 - 1
  · rw [if_pos ⟨by omega, c⟩]
    exact ⟨h, le_refl _, fun _ => c, fun _ => rfl⟩
  · rw [if_neg (fun k => c k.2)]
    show 0 ≤ (0 : Int) ∧ (0 : Int) ≤ band ∧ ((0 : Int) = band ↔ _)
    omega

end ProjModel.Gen.projections.Q5Crs
