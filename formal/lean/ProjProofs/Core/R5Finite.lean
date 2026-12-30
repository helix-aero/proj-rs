import ProjProofs.LemmasC
import ProjModel.Gen.merc.s00
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.tmerc.s00
import ProjModel.Gen.tmerc_approx.s00
import ProjModel.Gen.crs.s00
import ProjModel.Gen.projections.conversions.s00

/-! # Points that are no numbers; the units of a pipeline -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Finite

open LotC

variable {α : Type} [Num α]

/-- A point of a map with a coordinate that is infinite or no number is refused as such by the four projections of the crate that take points directly, whatever their parameters: no longitude
ever comes out of it. For any arithmetic, the one of the program included. -/
theorem r5_not_finite (xy : Gen.coord.Projected α) (h : Num.isFinite xy.east = false ∨ Num.isFinite xy.north = false) (m : Gen.merc.Mercator α) (l : Gen.lcc.Lcc α)
    (t : Gen.tmerc.Tmerc α) (a : Gen.tmerc_approx.ApproxTmerc α) :
    Gen.coord.Projected.is_finite (α := α) xy = false ∧ m.inverse (α := α) xy = .error .NonFinite ∧ l.inverse (α := α) xy = .error .NonFinite ∧
      t.inverse (α := α) xy = .error .NonFinite ∧ a.inverse (α := α) xy = .error .NonFinite := by
  have f : Gen.coord.Projected.is_finite (α := α) xy = false := by
    unfold Gen.coord.Projected.is_finite
    rcases h with h | h <;> simp [h]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · unfold Gen.merc.Mercator.inverse
    rw [f]; rfl
  · unfold Gen.lcc.Lcc.inverse
    rw [f]; rfl
  · unfold Gen.tmerc.Tmerc.inverse
    rw [f]; rfl
  · unfold Gen.tmerc_approx.ApproxTmerc.inverse
    rw [f]; rfl

end ProjModel.R5Finite
