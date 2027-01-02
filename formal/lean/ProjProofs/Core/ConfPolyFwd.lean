import ProjProofs.LemmasB
import ProjModel.Gen.projections.polyhedral.s01

/-! # `polyhedral`: the only refusal of the forward -/

namespace ProjModel.Gen.projections.polyhedral

open Real LemmasB

set_option linter.all false

/-- The forward refuses exactly the directions for which no face of the table is found, and with `OutsideDomain`. -/
theorem forward_refusal (self : Poly ℝ) (lam phi : ℝ) (e : engine.TransformError) :
    Poly.forward self lam phi = .error e ↔
      find_triangle self.tris (Poly.to_cart self lam phi) = none ∧ e = engine.TransformError.OutsideDomain := by
  unfold Poly.forward Poly.project_net
  cases h : find_triangle self.tris (Poly.to_cart self lam phi) with
  | none =>
    simp only [h, Rs.okOr, bind, Except.bind, pure, Except.pure, true_and]
    constructor
    · intro k; cases k; rfl
    · rintro rfl; rfl
  | some i =>
    simp only [h, Rs.okOr, bind, Except.bind, pure, Except.pure, reduceCtorEq, false_and, iff_false]

end ProjModel.Gen.projections.polyhedral
